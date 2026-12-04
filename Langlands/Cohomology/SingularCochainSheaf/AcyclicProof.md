# Acyclicity of the sheafified singular cochains: proof

`singularCochainSheafAcyclic` proves `SingularCochainSheafAcyclicStatement`: on a paracompact
Hausdorff space `X`, every term of the sheafified complex of `M`-valued singular cochains
`sheafComplex R M X` has zero ordinary cohomology in positive degrees. It follows Petersen, *A
remark on singular cohomology and sheaf cohomology* (arXiv:2102.06927v3), §1.5 (PDF p. 2): the
cochain sheaves are modules over the sheaf of all `R`-valued functions, hence fine, hence
acyclic.

## Multiplication by functions

- `basePoint σ` is the image under a singular simplex `σ` of a fixed point of the standard
  simplex (Mathlib's `default` point of `Convexity.StdSimplex`). Any fixed point works; it is
  compatible with restriction of simplices to smaller spaces.
- `multLin` and `mult M X k f` multiply a singular `k`-cochain `φ` on an open set by a function
  `f : X → R`: `(f · φ)(σ) = f(basePoint σ) • φ(σ)`. This is a morphism of presheaves of
  `R`-modules, additive in `f` (`multHom`), equal to the identity for `f = 1` (`mult_one`), and
  zero on open subsets of any open set where `f` vanishes (`mult_app_eq_zero`).
- `sheafMult M X k f` is its sheafification, an endomorphism of `(sheafComplex R M X).X k`.
  Vanishing passes to sheafifications (`vanishesOn_sheafMult`, through
  `vanishesOn_of_locallySurjective` and the local surjectivity of `toSheafify`).

## Partitions of unity

`hasPartitions_sheafComplex` gives partitions of unity subordinate to any locally finite open
cover `(U_i)` indexed by the points of a paracompact Hausdorff space. The space is normal, so the
cover has a shrinking `(V_i)` with `closure V_i ⊆ U_i` (Mathlib's
`exists_subset_iUnion_closure_subset`). Choose a well-order of the index set (Mathlib's
`exists_wellFoundedLT`) and let `A_i = V_i \ ⋃_{j < i} V_j`. Every point lies in exactly one
`A_i`, the least index whose `V_i` contains it. The endomorphisms
`sheafMult M X k (indicator of A_i)` vanish off `closure V_i ⊆ U_i`. Near each point only the
finitely many indices whose `U_i` meet a fixed neighborhood contribute, and there the indicator
functions sum to `1`.

The theorem then follows from `SheafPartition.isZero_ordinaryCohomology_succ_of_hasPartitions`
(module `Langlands.Cohomology.SingularCochainSheaf.FineAcyclic`).
