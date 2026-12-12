-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Geometry.IntervalClosedSignedCardinalityRefutation

open D5.S3.Combinatorics.Geometry
open scoped BigOperators symmDiff

namespace ElderLafreniere412

private theorem toggle_eq {m n : ℕ} (x : Point m n) (S : Set (Point m n)) :
    toggle x S = RowmotionEndpointTransport.toggle x S := by
  classical
  unfold toggle RowmotionEndpointTransport.toggle
  by_cases h : (S ∆ {x}).OrdConnected
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem trace_eq {m n N : ℕ} (e : Fin N ≃ Point m n)
    (S : Set (Point m n)) (k : ℕ) :
    trace e S k = RowmotionEndpointTransport.trace e S k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : k < N <;>
      simp [trace, RowmotionEndpointTransport.trace, h, ih, toggle_eq]

private theorem literalOrbit_eq {m n N : ℕ} (e : Fin N ≃ Point m n)
    (I : Set (Point m n)) :
    literalOrbit e I = RectangleRowmotionHomomesy.literalOrbit e I := by
  classical
  have step_eq : (fun S => trace e S N) = (fun S => RowmotionEndpointTransport.trace e S N) :=
    funext (fun S => trace_eq e S N)
  apply Finset.ext
  intro S
  calc
    S ∈ literalOrbit e I ↔ (∃ k : ℕ, (fun T => trace e T N)^[k] I = S) := by
      simp only [literalOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
    _ ↔ (∃ k : ℕ, (fun T => RowmotionEndpointTransport.trace e T N)^[k] I = S) := by
      rw [step_eq]
    _ ↔ S ∈ RectangleRowmotionHomomesy.literalOrbit e I := by
      simp only [RectangleRowmotionHomomesy.literalOrbit, Finset.mem_filter,
        Finset.mem_univ, true_and] <;> rfl

private theorem signedCardinality_eq {m n : ℕ} (I : Set (Point m n)) :
    signedCardinality I = IntervalClosedSignedCardinalityRefutation.signedCardinality I := by
  classical
  unfold signedCardinality IntervalClosedSignedCardinalityRefutation.signedCardinality
  refine Finset.sum_congr ?_ ?_
  · apply Finset.ext
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro x _
    rfl

end ElderLafreniere412

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro target
  apply IntervalClosedSignedCardinalityRefutation.result
  intro m n N hm hn parity e he I hI
  have extension : ElderLafreniere412.ReverseExtension e := by
    simpa only [ElderLafreniere412.ReverseExtension, RowmotionEndpointTransport.ReverseExtension]
      using he
  have total := target m n N hm hn parity e extension I hI
  simpa only [ElderLafreniere412.literalOrbit_eq, ElderLafreniere412.signedCardinality_eq]
    using total
