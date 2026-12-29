# Proof of the nonstandard bounds reduction

`ToralBoundsProof.nonstandardBoundsReduction` proves `NonstandardBoundsReductionStatement`
from the module `Langlands.Endoscopy.LieTrace.ToralBounds`: the toral cutoff sets and the
compactness of integral toral classes give `NonstandardBoundsStatement`. The proof is
elementary algebra and point-set topology, with the regularity of transported
parameters taken from `tripleClasses` (the first component of `TripleClassesStatement`).

## Algebraic lemmas

- `algebraMap_integral`: an element of the valuation ring `𝒪[F]` maps to an element of
  $K$ integral over `𝒪[F]`, by the scalar tower `𝒪[F] → F → K`.
- `toralIntegral_mul`: if `ToralIntegral A b X` and $a \in$ `𝒪[F]`, then
  `ToralIntegral A (a * b) X`, since a product of integral elements is integral.
- `exists_clear`: for a finite set of elements of $K$ algebraic over $F$ there is a nonzero
  $d \in$ `𝒪[F]` with $d x$ integral for every $x$ in the set. The proof is by induction on
  the finite set. An element algebraic over $F$ is algebraic over `𝒪[F]`
  (`IsFractionRing.isAlgebraic_iff`) and so has a nonzero integral multiple
  (`IsAlgebraic.exists_integral_multiple`). The scalings are then multiplied.
- `exists_transport`: for a $K$-linear map $L$ between the geometric torus Lie algebras
  `ToralPoint A.datum K` and `ToralPoint B.datum K` there is a nonzero $d \in F$ with
  `ToralIntegral A c X → ToralIntegral B (d * c) (L X)` for all $c$ and $X$. Choose
  $\mathbb Z$-bases $(\chi_i)$ and $(\psi_k)$ of the two character lattices and let $e_i$
  be the parameter sending $\chi$ to its $i$-th coordinate. Then
  $X = \sum_i X(\chi_i)\, e_i$, so
  $L X(\psi_k) = \sum_i X(\chi_i)\, (L e_i)(\psi_k)$. Every element of $K$ is algebraic
  over $F$ because $K$ is an algebraic closure. `exists_clear` gives one $d$ making all
  the finitely many coefficients $(L e_i)(\psi_k)$ integral. Integral elements form the
  subalgebra `integralClosure 𝒪[F] K`, so $dc\,(LX)(\psi_k)$ is integral, and
  $dc\,(LX)(\psi)$ is integral for every character $\psi = \sum_k n_k \psi_k$.

## Uniform scaling on a compact set

`exists_uniform` takes cutoff sets $U_c$ with the open, invariance, exactness and
exhaustion properties of `ToralCutoffStatement` and a compact set $C$. It gives a nonzero
$c$ such that whenever an element $y$ of the rational locus of a regular parameter $X$ has
a rational conjugate in $C$, `ToralIntegral A c X` holds. The open sets $U_b$, with $b$
nonzero in `𝒪[F]`, cover $C$, so finitely many of them do. Let $c$ be the product of
their scalings. If $g \cdot y \in U_b$, invariance gives $y \in U_b$ and exactness gives
`ToralIntegral A b X`. Since $c$ is $b$ times a product of elements of `𝒪[F]`,
`toralIntegral_mul` gives `ToralIntegral A c X`.

## The reduction

Let `T : LeviTriple A B`. Both groups are connected reductive by the quasi-split fields
`T.first` and `T.second`. Take cutoff sets $U^A$ and $U^B$, and take scalings $d$ for
`T.lieMap` and $d'$ for its inverse from `exists_transport`.

For the orientation from `firstRows T` to `secondRows T`, let $C$ be compact in the Lie
algebra of `A` and let $c$ come from `exists_uniform`. The rows chosen are those whose
transported parameter `T.lieMap r.X` satisfies `ToralIntegral B (d * c)`, and the
target set is $U^B_{dc}$, which is open and closed.

- The first-side points of the chosen rows lie in the rational locus of `r.X`, which
  satisfies `ToralIntegral A (d' * (d * c))` by the inverse transport. They are bounded by
  `ToralCompactnessStatement` for `A`.
- The second-side points lie in the rational locus of `T.lieMap r.X`, which is regular by
  `tripleClasses`. They are bounded by `ToralCompactnessStatement` for `B` and $dc$.
- A row with a point having a rational conjugate in $C$ has `ToralIntegral A c r.X`, by
  the choice of $c$. The transport then shows that the row is chosen.
- For a point of a row on the second side, invariance of $U^B_{dc}$ and exactness on the
  regular parameter `T.lieMap r.X` show that a conjugate lies in $U^B_{dc}$ exactly when
  the row is chosen.

The other orientation is the same with the roles exchanged. The chosen rows are those with
`ToralIntegral A (d' * c) r.X`, the target set is $U^A_{d'c}$, and the identity
`T.lieMap.symm (T.lieMap X) = X` brings parameters back to `A`.
