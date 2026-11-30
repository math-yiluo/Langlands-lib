# Connected covers of the punctured line split at both ends are trivial

The module `Langlands.Correspondence.Laumon.SplitCoverTrivial` proves `isIso_of_isSplitCoverAt`:
for an algebraically closed field `κ`, a connected finite étale cover `P` of `𝔾_m` split at `0` and at `∞`
(`IsSplitCoverAt`) has `P.obj.hom` an isomorphism.

## Proof

Let `Y` be the normalization of `ℙ¹` in `P` (`Scheme.normalization_comp_of_finite_etale` for the
open `𝔾_m ⊆ ℙ¹`): an integral scheme with integrally closed local rings, finite over `ℙ¹` by `f`,
containing `P` as the open `f⁻¹(𝔾_m)` through `j`.

1. `Y` is a smooth proper geometrically connected curve over `κ`: smooth of relative dimension
   one by `smoothOfRelativeDimension_one_of_isIntegrallyClosed_stalk` (its dimension is that of
   the dense open `P`, which is `1`), proper as finite over `ℙ¹`, geometrically connected over the
   separably closed `κ` (`GeometricallyConnected.of_connectedSpace_of_isSepClosed`); `f` maps
   generic point to generic point.
2. `κ(Y) / κ(ℙ¹)` is separable: the map of function fields of the formally unramified morphism
   `j ≫ f = P → 𝔾_m → ℙ¹` is separable (`isSeparable_functionFieldMap`: the local map at the
   generic point is a formally unramified, essentially finite type map of fields), and it is the
   map of `f` followed by the isomorphism of `j` (`functionFieldMap_comp`).
3. Every closed point of `Y` has ramification index `1`: over `𝔾_m` because `j ≫ f` is
   unramified (`ramificationIndex_eq_one_of_map_maximalIdeal_eq`), over the ends `0` and `∞`
   (`mem_range_or_eq_endProjectivePoint`) by `ramificationIndex_eq_one_of_forall_algHom_mem_endField`
   with `forall_algHom_mem_range_of_isSplitCoverAt`.
4. By the Riemann–Hurwitz formula `curveRiemannHurwitzDifferent`, `[κ(Y) : κ(ℙ¹)] = 1`
   (`finrank_eq_one_of_forall_ramificationIndex_eq_one`),
   so the map of function fields of `P → 𝔾_m` is surjective.
5. `isIso_of_functionFieldMap_surjective`: a finite morphism of integral affine schemes onto one
   with integrally closed ring of sections whose map of function fields is surjective is an
   isomorphism — every section of `P` is integral over `Γ(𝔾_m)` and lies in its fraction field.
   `Γ(𝔾_m)` is a Dedekind domain (`isDedekindDomain_of_isAffineOpen_of_isIntegrallyClosed_stalk`).
