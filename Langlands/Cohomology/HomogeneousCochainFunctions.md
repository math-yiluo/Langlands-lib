# Homogeneous cochains as functions

`Langlands/Cohomology/HomogeneousCochainFunctions.lean`, namespace `Langlands.HomogeneousCochain`.

For a type `X` and an abelian group `M`, the functions `(Fin (n + 1) → X) → M` are the
homogeneous `n`-cochains on `X` with values in `M`, with the deletion (alternating face)
differential

`(d n F) x = ∑ i : Fin (n + 2), (-1) ^ i • F (x ∘ Fin.succAbove i)`.

This is the classical homogeneous standard complex of group cohomology (for `X` a group `π`,
the invariant cochains compute `H^n(π, M)`); here no group structure and no continuity is
imposed, so that the complex can be manipulated pointwise. The file contains the algebra used
by the Artin–Schreier descent of `Langlands/Cohomology/ArtinSchreierCochainDescent.lean`.

## Declarations

- `d n : ((Fin (n + 1) → X) → M) →+ ((Fin (n + 2) → X) → M)`, the deletion differential, and
  `d_apply`.
- `cosimplicial X M`: the cosimplicial abelian group `[n] ↦ ((Fin (n + 1) → X) → M)` whose cofaces
  are precomposition with the face maps; `cosimplicial_objD`: the differential of its alternating
  coface map complex is `d n`.
- `d_d : d (n + 1) (d n F) = 0`, deduced from Mathlib's
  `AlgebraicTopology.AlternatingCofaceMapComplex.d_squared` through `cosimplicial_objD`.
- `d_comp`: an additive map `φ : M →+ N` commutes with `d`.
- `IsRightInvariant K F`: `F` is unchanged when each argument is multiplied on the right by an
  element of `K`; `isRightInvariant_d`: `d` preserves it.
- `IsEquivariant σ F` for `σ : π → M →+ M`: `F (g * x) = σ g (F x)` for the diagonal left
  multiplication; `isEquivariant_d`: `d` preserves it. For the trivial action this is invariance.
- `cone c a F x = ∑ k, c k * F (Fin.cons (a k) x)` for a finite family of coefficients `c k` in a
  ring and points `a k` of `X`; `cons_comp_succ_succAbove`, `d_cons` (the differential evaluated
  at `Fin.cons b x`), `d_mulLeft`, `d_cone`.
- `d_cone_add_cone_d`: when `∑ k, c k = 1`, `d n (cone c a F) + cone c a (d (n + 1) F) = F`, the
  contracting-homotopy identity of the cone over the points `a k` (the usual homotopy
  `F ↦ F (b, ·)` of the standard resolution, averaged with the weights `c k`);
  `d_cone_of_d_eq_zero`: a cocycle of positive degree is then the differential of its cone.
