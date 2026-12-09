# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Signed cardinality under rowmotion on interval-closed sets (Elder–Lafrenière–McNicholas–Striker–Welch, Conjecture 4.12)

## Original statement

    Let $m\in\{2,3\}$ and $n\ge 1$ be integers with $m+n-1$ even. For every such $m,n$, is signed cardinality $0$-mesic under rowmotion on the interval-closed sets of $[m]\times[n]$? Equivalently, does every rowmotion orbit $O$ satisfy $\sum_{I\in O}\operatorname{SC}(I)=0$?

## Source or original work

    Jennifer Elder, Nadia Lafrenière, Erin McNicholas, Jessica Striker, and Amanda Welch, Toggling, rowmotion, and homomesy on interval-closed sets, arXiv:2307.08520v2 (20 September 2023). §4.2, Conjecture 4.12, p. 29.

## Definitions and assumptions

    Here $[k]=\{1,\ldots,k\}$ with its usual order, and $[m]\times[n]$ has the coordinatewise order. A subset $I$ is interval-closed if $x,z\in I$ and $x\le y\le z$ imply $y\in I$.
    
    The toggle at $x$ reverses membership of $x$ when the resulting set is interval-closed, and otherwise leaves the set as it was. Rowmotion applies each toggle once in the reverse order of a linear extension. The orbit of $I$ consists of the distinct iterates of rowmotion starting at $I$, including $I$ itself.
    
    The rank of $(i,j)$ is $i+j-2$. Its weight is $1$ at even rank and $-1$ at odd rank. The signed cardinality $\operatorname{SC}(I)$ is the sum of these weights over $I$. The orbit average is the sum of $\operatorname{SC}$ over the orbit divided by the number of distinct sets in the orbit.
