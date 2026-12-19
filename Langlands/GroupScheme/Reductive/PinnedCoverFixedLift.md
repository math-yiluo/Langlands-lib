# Lifting canonical pinned comparisons to the simply connected cover models

Module `Langlands.GroupScheme.Reductive.PinnedCoverFixedLift`.

## Mathematical content

For a pinned affine model `M` (`Langlands.GroupScheme.AffinePinnedModel`), write `M.scCover`
for its simply connected cover model and `π_M = M.scCoverHom : M.scCover.group ⟶ M.group`
for the covering homomorphism (module `Langlands.GroupScheme.Reductive.PinnedCoverModel`).
When the coroots of `M` span a finite-index sublattice of the character lattice, `π_M` is an
isogeny that maps the coordinate torus of the cover model into the coordinate torus of `M` by
the torus map whose pullback on characters is `M.scCoverWeightMap`. When the geometric fibres
of `M.group` are semisimple, `π_M` is a central isogeny.

For models `M`, `N`, a test scheme `T` with maps `f : T ⟶ M.base` and `g : T ⟶ N.base`, and
a based equivalence `θ` of root data from `N` to `M`, the Library's
`AffinePinnedModel.fixedComparison θ hθ hAffine f g` is the canonical isomorphism
`M_T ≅ N_T` that preserves the coordinate tori (acting on them by the torus isomorphism
`fixedTorusIso θ T` with character pullback `θ.weightMap`) and the pinnings. A *lift* of a
homomorphism `e : M_T ⟶ N_T` is a homomorphism
`ψ : (M.scCover.group)_T ⟶ (N.scCover.group)_T` with `ψ ≫ (π_N)_T = (π_M)_T ≫ e`
(`CentralLift.HasLift`, module `Langlands.GroupScheme.Reductive.CentralLiftDescent`).

The module proves:

> Let `M`, `N` be pinned affine models whose groups have semisimple geometric fibres. Over
> every common test scheme `T`, the canonical pinned comparison selected by a lattice label
> `d : ComparisonLabel M N` (that is, `d.representative affinePinnedIsomorphismTheorem f g`)
> lifts through `(π_M)_T` and `(π_N)_T`.

This is the step in the construction of simply connected central covers (B. Conrad,
*Reductive group schemes*, 2014, Exercise 6.5.2(i)) in which the canonical pinned
isomorphisms of split groups are lifted to their simply connected central covers. In
classical terms: an isomorphism of split groups that respects the pinnings is determined by
the isomorphism of based root data, and the induced isomorphism of the simply connected
based root data gives an isomorphism of the covers compatible with it.

## Proof

The core statement is `hasLift_fixedComparison`. Its hypotheses are: a based equivalence `θ`
of the root data of `M` and `N`; a based equivalence `θ'` of the root data of the cover
models compatible with `θ` on characters,
`θ'.weightMap (N.scCoverWeightMap m) = M.scCoverWeightMap (θ.weightMap m)`; finite index of
the coroot lattices of `M` and `N`; and semisimple geometric fibres for `N`. Let
`E = fixedComparison θ` and `E' = fixedComparison θ'` (for the cover models) over `T`.

1. **Torus agreement.** Consider the two isogenies
   `φ₂ = (π_M)_T ≫ E` and `φ₁ = E' ≫ (π_N)_T` from `(M.scCover.group)_T` to `N_T`. On the
   coordinate torus of the cover model, both equal a torus homomorphism followed by the
   coordinate torus inclusion of `N_T`. For `φ₂` its character pullback is
   `M.scCoverWeightMap ∘ θ.weightMap`, and for `φ₁` it is
   `θ'.weightMap ∘ N.scCoverWeightMap`. These agree by the compatibility of `θ'` with `θ`.
   The computation identifies the torus map of `π_M` with the torus homomorphism attached to
   `M.scCoverWeightMap` (`scCoverTorus_eq`, by comparing characters on points). It moves this
   identity through base change (`scCover_inclusionOver_comp`, using
   `splitTorus.baseChange_groupHom_exponentHom`) and composes torus homomorphisms by
   `splitTorus.exponentHom_comp`.
2. **Torus rigidity.** By the Library theorem `reductiveIsogenyTorusRigidity` (Conrad 2014,
   Corollary 6.1.15), two isogenies of reductive group schemes that agree on a maximal torus
   are, fppf-locally on the base, conjugate by points of the target torus. The hypotheses are
   supplied by the base changes of the reductive groups, closed subgroups and fibrewise
   maximal tori of the models (`IsReductive.baseChange`,
   `splitTorus.isClosedSubgroup_coordinateBaseChange`,
   `splitTorus.isFibrewiseMaximalTorus_coordinateBaseChange`). The isogeny hypotheses come
   from the isogeny `π_M` (`scCoverHom_isIsogeny`), its base change, and composition with
   isomorphisms.
3. **Descent of the lift.** `CentralLift.hasLift_of_cover_conj` turns fppf-local conjugacy of
   `(π_M)_T ≫ E` with `E' ≫ (π_N)_T` into a lift of `E`. It requires two facts. First, every
   point of the base-changed cover group is fppf-locally a product of commutators, by the
   Library theorem `relativeSemisimpleFppfPerfect` applied to the cover model, whose
   geometric fibres are simply connected, hence semisimple. Second, `(π_N)_T` is a central
   isogeny.

`hasLift_representative` reduces to this. If `T` is empty, every homomorphism lifts
(`CentralLift.hasLift_of_isEmpty`). Otherwise a point of `T` gives points of `M.base` and
`N.base`, so the coroot lattices have finite index (`finite_corootSpan_quotient`). The
label's based equivalence `d.rootEquiv` then has a compatible based equivalence of the cover
root data, by `exists_scCover_rootEquiv` (module
`Langlands.GroupScheme.Reductive.PinnedCoverRootEquiv`). By definition, the canonical
representative is `fixedComparison d.rootEquiv d.simple_iff`.

## Declarations

- `splitTorus.baseChange_groupHom_exponentHom`: the base change along `b : S' ⟶ S` of the
  torus homomorphism `exponentHom S I J w` is `exponentHom S' I J w`, conjugated by the
  canonical coordinate identifications `splitTorus.baseChangeIso`.
- `CentralLift.hasLift_of_isEmpty`: over an empty base, every homomorphism lifts.
- `AffinePinnedModel.scCoverTorus_eq`: when the coroots have finite index, the torus map
  `P.scCoverTorus hfin` of the covering homomorphism is the torus homomorphism
  `exponentHom P.base P.scCover.coordinates P.coordinates P.scCoverWeightMap`.
- `AffinePinnedModel.scCover_inclusionOver_comp`: for every `b : T ⟶ P.base`, the coordinate
  torus inclusion of the cover model over `T` followed by `(π_P)_T` equals the torus
  homomorphism attached to `P.scCoverWeightMap` followed by the coordinate torus inclusion of
  `P` over `T`.
- `AffinePinnedModel.hasLift_fixedComparison`: the core lifting statement described above.
- `AffinePinnedModel.hasLift_representative`: for models `M`, `N` with semisimple geometric
  fibres, every canonical pinned comparison `d.representative affinePinnedIsomorphismTheorem
  f g` lifts through the base-changed covering homomorphisms.
