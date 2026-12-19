# Lifting comparisons of pinned models to their simply connected cover models

Module `Langlands.GroupScheme.Reductive.PinnedCoverComparisonLift`.

## Mathematical content

For a pinned affine model `M` (`Langlands.GroupScheme.AffinePinnedModel`), write `M.scCover`
for its simply connected cover model and `π_M = M.scCoverHom : M.scCover.group ⟶ M.group`
(module `Langlands.GroupScheme.Reductive.PinnedCoverModel`). When the geometric fibres of
`M.group` are semisimple, `π_M` is a central isogeny. For a test scheme `T` with maps
`f : T ⟶ M.base` and `g : T ⟶ N.base`, a *comparison* is an isomorphism
`e : M_T ≅ N_T` of the pulled-back groups. A *lift* of `e` is a homomorphism
`ψ : (M.scCover.group)_T ⟶ (N.scCover.group)_T` with `ψ ≫ (π_N)_T = (π_M)_T ≫ e`
(`CentralLift.HasLift`).

The module proves:

> Let `M`, `N` be pinned affine models whose groups have semisimple geometric fibres.
> Suppose that for every test scheme `V` and every full lattice label `d` of pinned
> comparisons from `M` to `N`, the canonical pinned comparison selected by `d` over `V`
> lifts. Then every comparison `e : M_T ≅ N_T` over every test scheme `T` lifts. If the
> same holds with `M` and `N` exchanged, `e` lifts to an isomorphism of the base-changed
> cover groups.

This is the step in the construction of simply connected central covers (B. Conrad,
*Reductive group schemes*, 2014, Exercise 6.5.2(i)) which reduces the functoriality of the
cover in arbitrary isomorphisms to the canonical pinned isomorphisms. The canonical
comparisons are `ComparisonLabel.representative` for the label type
`ComparisonLabel M N` (module `Langlands.GroupScheme.Reductive.PinnedComparisonLabels`),
using the Library theorem `affinePinnedIsomorphismTheorem`. The hypothesis that they lift
is an explicit argument of the theorems here.

## Proof

1. By the Library theorem `fppfLocalPinnedNormalizationExistence`, there is an fppf
   surjection `q : U ⟶ T`, a locally pinned comparison `d` over `U` and a point `c` of
   `M_U` such that the pullback of `e` to `U` is `inn(c) ≫ d`.
2. The inner automorphism `inn(c)` of `M_U` lifts through the central isogeny `(π_M)_U`
   by `CentralLift.hasLift_of_conj` (with `d := 𝟙`).
3. By `exists_open_comparisonLabel`, every point of `U` has an open neighbourhood `W` on
   which `d` restricts to a canonical comparison `ℓ.representative`. That comparison lifts
   by hypothesis. These local lifts glue to a lift of `d` over `U` by `hasLift_of_opens`,
   which applies `CentralLift.hasLift_of_cover` to the Zariski covering.
4. Lifts compose (`CentralLift.HasLift.comp`), so the pullback of `e` to `U` lifts. It then
   descends along `q` by `CentralLift.hasLift_of_fppf`.
5. Descent of lifts needs two facts. Every point of the source cover group is fppf-locally
   a product of commutators, because the cover model is reductive with simply connected,
   hence semisimple, geometric fibres (`scCover_locallyCommutator`, from the Library
   theorem `relativeSemisimpleFppfPerfect`). The target map has central kernel, because a
   base change of a central isogeny is a central isogeny.
6. For the isomorphism, let `ψ` lift `e` and `ψ'` lift `e⁻¹`. Then `ψ ≫ ψ'` and `𝟙` agree
   after composing with `(π_M)_T`. By rigidity through central kernels
   (`eq_of_comp_eq_of_locallyCommutator`, module
   `Langlands.GroupScheme.Reductive.SemisimpleCentralRigidity`) they are equal, and
   symmetrically `ψ' ≫ ψ = 𝟙`.

Steps 1–4 move between a pullback along a composite `r ≫ f` and the iterated pullback
along `f` and then `r`. `hasLift_baseChange_of_comp` makes this identification, using the
naturality of the composite base-change isomorphisms.

## Declarations

- `CentralLift.hasLift_baseChange_of_comp`: for `f : T ⟶ S₁`, `g : T ⟶ S₂`,
  `π₁ : C₁ ⟶ G₁`, `π₂ : C₂ ⟶ G₂`, `e : G₁_T ≅ G₂_T` and `r : V ⟶ T`, a lift of the
  pulled-back comparison
  `baseChangeCompIso f r G₁ ≪≫ (baseChange r).mapIso e ≪≫ (baseChangeCompIso g r G₂).symm`
  through the base changes along `r ≫ f`, `r ≫ g` gives a lift of `(baseChange r).map e.hom`
  through the iterated base changes. For models, that pulled-back comparison is
  `pullComparison e r`.
- `CentralLift.hasLift_of_opens`: if `C` has fppf-locally commutator points and `πD` has
  central kernel, a lift exists once it exists after restriction to an open neighbourhood
  `W x` of each point `x`.
- `AffinePinnedModel.scCover_locallyCommutator`: every point of every base change of
  `M.scCover.group` is fppf-locally a product of commutators.
- `AffinePinnedModel.hasLift_comparison`: given semisimple geometric fibres for `M` and `N`
  and the hypothesis that all canonical pinned comparisons `M → N` lift, every comparison
  `e : M_T ≅ N_T` lifts.
- `AffinePinnedModel.exists_iso_lift`: with the hypothesis in both directions, every
  comparison `e` lifts to an isomorphism
  `e' : (M.scCover.group)_T ≅ (N.scCover.group)_T` with
  `e'.hom ≫ (π_N)_T = (π_M)_T ≫ e.hom`.
