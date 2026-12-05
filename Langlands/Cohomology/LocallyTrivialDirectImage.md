# Direct images along locally trivial maps with locally constant coefficients

Let `π : T → B` be a continuous map, `G` a sheaf of `R`-modules on `T` identified with the
sheaf of locally constant `M`-valued functions (`eG : G ≅ LocallyConstantFunctions.sheaf T R M`),
and `I` an injective resolution of `G`. The direct image `π_* I` computes `Rπ_* G`. Suppose
`π` is a product projection `V × F → V` over an open `V`. Then over a contractible open
`W ⊆ V` the cohomology of `π_* I (W) = I(π⁻¹W)` is the cohomology of the model fibre `F`, and
restriction between contractible opens inside `V` is bijective. If `B` has a basis of
contractible open sets and such trivializing opens cover `B`, every point has a neighbourhood
where the cohomology presheaf has sections isomorphic to the model fibre cohomology and the
germ maps from those sections are bijective. When the model fibres have finite cohomology in
degrees zero and one and vanishing cohomology in higher degrees, this gives finite locally
constant cohomology sheaves of `π_* I` in degrees zero and one and vanishing in higher degrees.

## Trivializations

A trivialization over `V ⊆ B` is a homeomorphism `e : π⁻¹(V) ≃ₜ V × F` whose first coordinate
is the restriction of `π` (hypothesis `he`), the data of Mathlib's
`IsHomeomorphicTrivialFiberBundle F (V.restrictPreimage π)`.

- `proj_symm` and `apply_eq`: `e` lies over `V`, in both directions.
- `fibreHomeomorph e he hb`: for `b ∈ V`, the model fibre `F` is homeomorphic to the fibre
  `π⁻¹{b}`, by `y ↦ e⁻¹(b, y)`.
- `restrictHomeomorph e he W hW`: for an open `W ⊆ V`, the preimage of `W` is homeomorphic to
  `W × F`.
- `fibreProjection e W hW`: the projection of the preimage of `W` to `F`.
  `fibreProjection_eq` writes it as `restrictHomeomorph` followed by the second projection, and
  `inclusion_comp_fibreProjection` records its compatibility with the inclusions of preimages.
- `isIso_lcPullback_fibreProjection` shows that for contractible `W`, pullback along the
  projection to `F` is an isomorphism on cohomology with locally constant coefficients.
  First pull back along `W × F → F` (`isIso_lcPullback_prodSnd` in
  `LocallyConstantHomotopyInvariance`), then along the homeomorphism `π⁻¹(W) ≃ₜ W × F`.
- `isIso_lcPullback_inclusion`: for contractible opens `W' ≤ W ⊆ V`, pullback along the
  inclusion of the preimage of `W'` in the preimage of `W` is an isomorphism. Both projections
  to `F` induce isomorphisms and the inclusion commutes with them.

## The cohomology presheaf of the direct image

- `directImageComplex π R I` is the direct image `π_* I`, a complex of sheaves on `B`.
- `presheafIso π R eG I q W`: the value on an open `W` of its cohomology presheaf
  (`HomologyPresheaf.homologyPresheaf`) is `lcCohomology R M (π⁻¹ W) q`. The sections of
  `π_* I` over `W` are the sections of `I` over `π⁻¹(W)`, and
  `OpenRestriction.lcSectionsCohomologyIso` applies.
- `presheafIso_naturality`: under these identifications, the restriction maps of the presheaf
  are the pullbacks along the inclusions of preimages.

## Rows

- `bijective_map_of_contractible`: restriction of the cohomology presheaf between contractible
  opens inside a trivializing open is bijective.
- `exists_good_neighbourhood`: assume every neighbourhood of every point of `B` contains an
  open contractible neighbourhood of the point. Then a point `t` of a trivializing open `V` has
  an open neighbourhood `W ⊆ V` with two properties. All germ maps of the cohomology presheaf
  from `W` are bijective (`HomologyPresheaf.bijective_germ_of_bijective_map`, using smaller
  contractible neighbourhoods of each point of `W`). Its sections over `W` in each degree are
  isomorphic to the cohomology of `F`.
- `directImage_rows`: assume that `B` has a basis of contractible open sets in this sense, and
  that every point of `B` has an open neighbourhood `V` over which `π` is homeomorphic to a
  product projection `V × F → V`. Assume also that the model fibre's cohomology with locally
  constant coefficients vanishes in degrees at least two and is finite in degrees zero and one.
  Then the cohomology sheaves of `π_* I` vanish in degrees at least two and are finite locally
  constant (`TopCat.Sheaf.IsFiniteLocallyConstant`) in degrees zero and one. Each cohomology
  sheaf is the sheafification of the cohomology presheaf
  (`HomologyPresheaf.sheafifyHomologyPresheafIso`). The good neighbourhoods give the hypotheses
  of `isZero_presheafToSheaf` and `isFiniteLocallyConstant_presheafToSheaf`, and
  `IsFiniteLocallyConstant.of_iso` transports finite local constancy along that isomorphism.
