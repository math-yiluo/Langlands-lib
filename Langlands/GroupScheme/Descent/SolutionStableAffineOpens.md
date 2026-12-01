# Stable affine opens from a solution of a descent datum

The module `Langlands.GroupScheme.Descent.SolutionStableAffineOpens` proves the easy direction
of the descent criterion of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.1
Theorem 6(b), printed p. 136 (literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`;
printed page `p` is PDF page `p + 7`), for actual Čech descent data on group schemes: a datum
with a solution, along an affine morphism, admits a cover by affine open subschemes stable
under the datum. BLR state Theorem 6(b) for affine `S` and `S'`: a descent datum on an
`S'`-scheme `X'` is effective if and only if `X'` can be covered by quasi-affine, or
alternatively affine, open subschemes stable under it; they call the only-if part trivial.
The module then deduces
`Langlands.GroupScheme.Descent.DvrSmoothStableQuasiAffineCoverStatement` from
`Langlands.GroupScheme.Descent.DvrSmoothGroupSchemeDescentStatement`.

## Declarations

Throughout, `p : S ⟶ B` is a morphism of schemes, `G` a group scheme over `S`,
`D : Datum p G` an actual Čech descent datum and `s : Solution D` a solution (module
`Langlands.GroupScheme.Descent.Data`): a group scheme `s.obj` over `B` with an isomorphism
`s.iso : (baseChange p).obj s.obj ≅ G` compatible with the canonical datum of the base change
and with `D`.

The projection and its relation equality are defined in `SchemeSolution`.

- `Solution.schemeProj s : G.X.left ⟶ s.obj.X.left` is the underlying scheme map of `s.iso.inv`
  followed by the first projection `pullback.fst s.obj.X.hom p` of the base change to `s.obj`.
- `Solution.schemeProj_relation`: `D.source ≫ s.schemeProj = D.target ≫ s.schemeProj`. Here `D.source` and
  `D.target` are the two endpoint maps of the relation scheme of `D` (module
  `Langlands.GroupScheme.Descent.DatumRelation`).
- `Solution.preimage_source_eq`: for every open `V` of `s.obj.X.left`, the open
  `W = s.schemeProj ⁻¹ᵁ V` of `G.X.left` satisfies `D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W`.
- `Solution.isIso_iso_inv` (instance): the underlying scheme map of `s.iso.inv` is an
  isomorphism.
- `Solution.isAffineHom_schemeProj` (instance): if `p` is an affine morphism, so is `s.schemeProj`.
- `Solution.exists_stable_affine`: if `p` is affine, every point `x` of `G.X.left` lies in an
  open `W` with `D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W` and `IsAffineOpen W`.
- `dvrSmoothStableQuasiAffineCover_of_descent`:
  `DvrSmoothGroupSchemeDescentStatement.{u} → DvrSmoothStableQuasiAffineCoverStatement.{u}`.

## Proofs

`preimage_source_eq` rewrites both inverse images as inverse images under the composites
`D.source ≫ s.schemeProj` and `D.target ≫ s.schemeProj` (`Scheme.Hom.comp_preimage`) and uses
`schemeProj_relation`.

`isAffineHom_schemeProj`. Affine morphisms are stable under base change, so the projection
`pullback.fst s.obj.X.hom p` is affine when `p` is (`MorphismProperty.pullback_fst`);
isomorphisms are affine and affine morphisms are stable under composition.

`exists_stable_affine` chooses an affine open `V` of `s.obj.X.left` containing `s.schemeProj x`
(`exists_isAffineOpen_mem_and_subset`) and takes `W = s.schemeProj ⁻¹ᵁ V`: it contains `x`, it is
stable by `preimage_source_eq`, and it is affine because the inverse image of an affine open
under an affine morphism is affine (`IsAffineOpen.preimage`).

`dvrSmoothStableQuasiAffineCover_of_descent`. Given the hypotheses of
`DvrSmoothStableQuasiAffineCoverStatement`, the hypothesis
`DvrSmoothGroupSchemeDescentStatement` (which has the same hypotheses) gives a solution `s`
of `D`. The morphism `Spec R' ⟶ Spec R` is a morphism of affine schemes and hence affine
(Mathlib's instance `isAffineHom_of_isAffine`), so `exists_stable_affine` gives, for each point
`x`, a stable affine open `W` containing `x`. An affine scheme is quasi-affine (Mathlib's
instance for `Scheme.IsQuasiAffine`), so `W.toScheme` is quasi-affine.

The converse direction of BLR §6.1 Theorem 6(b), and the group scheme descent itself, are not
proved in this module.
