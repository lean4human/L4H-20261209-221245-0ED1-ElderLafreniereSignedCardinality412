import Mathlib

open scoped BigOperators symmDiff

abbrev ElderLafreniere412.Point (m n : ℕ) := Fin m × Fin n

/-- A complete enumeration in which each strictly larger point comes first. -/
def ElderLafreniere412.ReverseExtension {P : Type*} [PartialOrder P] {N : ℕ}
    (e : Fin N ≃ P) : Prop :=
  ∀ x y : P, x < y → (e.symm y).val < (e.symm x).val

/-- Toggle membership of the point when the resulting set is interval-closed. -/
noncomputable def ElderLafreniere412.toggle {P : Type*} [PartialOrder P]
    (x : P) (S : Set P) : Set P := by
  classical
  exact if (S ∆ {x}).OrdConnected then S ∆ {x} else S

/-- One rowmotion step is the state after all N toggles in the enumeration. -/
noncomputable def ElderLafreniere412.trace {P : Type*} [PartialOrder P] {N : ℕ}
    (e : Fin N ≃ P) (I : Set P) : ℕ → Set P
  | 0 => I
  | k + 1 =>
    if h : k < N then
      ElderLafreniere412.toggle (e ⟨k, h⟩) (ElderLafreniere412.trace e I k)
    else ElderLafreniere412.trace e I k

/-- The distinct states reached by iterating rowmotion from I. -/
noncomputable def ElderLafreniere412.literalOrbit {m n N : ℕ}
    (e : Fin N ≃ ElderLafreniere412.Point m n) (I : Set (ElderLafreniere412.Point m n)) :
    Finset (Set (ElderLafreniere412.Point m n)) := by
  classical
  exact Finset.univ.filter (fun S => ∃ k : ℕ, (fun T => ElderLafreniere412.trace e T N)^[k] I = S)

/-- Definition 3.17 with zero-based coordinates. -/
def ElderLafreniere412.signedWeight {m n : ℕ} (x : ElderLafreniere412.Point m n) : ℤ :=
  if Even (x.1.val + x.2.val) then 1 else -1

noncomputable def ElderLafreniere412.signedCardinality {m n : ℕ}
    (I : Set (ElderLafreniere412.Point m n)) : ℤ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => x ∈ I), ElderLafreniere412.signedWeight x

/-- Conjecture 4.12 of Elder, Lafrenière, McNicholas, Striker and Welch. -/
def wishpool_target_prop : Prop :=
  ∀ (m n N : ℕ), (m = 2 ∨ m = 3) → 1 ≤ n → Even (m + n - 1) →
    ∀ (e : Fin N ≃ ElderLafreniere412.Point m n), ElderLafreniere412.ReverseExtension e →
      ∀ (I : Set (ElderLafreniere412.Point m n)), I.OrdConnected →
        ∑ S ∈ ElderLafreniere412.literalOrbit e I, ElderLafreniere412.signedCardinality S = 0
