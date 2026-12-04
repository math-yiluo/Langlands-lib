# A fixed facet in a common apartment

## Translations by cocharacters

This section works in the generality of an arbitrary field `k` with an
integer-valued valuation `v`, an affine group scheme `H` over `k` and
building data `B : IntegerValuationBuildingData v H`.
`cocharacterPoint_smul_translatedApartmentMap` shows that evaluating `-ν` at
an element of order one translates the translated apartment `g · B.S` by the
direction of `ν`. `cocharacterPoint_smul_translatedApartmentMap_of_factor`
states the same for a torus `S` mapped into the chart torus by `f`, with
direction `ν ≫ f`. `normalizer_smul_cocharacterStep` shows that a normalizer
element `n` moves a cocharacter step to the step in the direction of
`ν ≫ σ_n`, where `σ_n` is the torus automorphism induced by `n`.

## Fixed segments

From here on, the results concern the building over the maximal unramified
extension. `F` is a nonarchimedean local field and `K = F^ur` is the actual
field `inertiaFixedField F`. `H` is an affine group scheme over `K`, and
`B : MaximalUnramified.BuildingData F H` is building data for `H` over `K`
with the integer-valued valuation `MaximalUnramified.valuation F`; these data
supply the connected reductivity of `H` and its chart torus `B.S`. The
integer ring of `K` is Henselian with algebraically closed residue field, as
used by the starting-apartment results of `ThetaFixedTorusApartment`. `Θ` is
a group acting on `H` by `θ` and on the reduced building of `B` by `ρ`, a
chart action along `θ` (`IsThetaBuildingAction`).

`IsThetaBuildingAction.map_translatedApartmentMap_lineMap` shows that a chart
action `ρ t` carries affine interpolation between two points of a translated
apartment to affine interpolation, with the same parameter, between their
images in any translated apartment containing them. Let `S` map into `H`
through `f ≫ B.i ≫ Int(g)`, fixed by every `θ t`. Let `g · a` be fixed by
every `ρ t`. `IsThetaBuildingAction.fixed_cocharacterStep` shows that then
`g · (ε · ν + a)` is fixed for every cocharacter `ν` of `S` and every
`0 ≤ ε ≤ 1`. Equivariance fixes the endpoint `ε = 1`, and interpolation fixes
the segment.

## The fixed facet

`FixedTorusFacetData B ρ i y` records, for a split torus `i : S → H` and a
building point `y`:

- rational points `translate` and `conjugator`;
- a torus map `torusHom : S ⟶ B.S` with
  `i ≫ Int(conjugator) = torusHom ≫ B.i ≫ Int(translate)`;
- a subset of the apartment that is bounded above under every affine
  function and is pointwise fixed by every `ρ t` after translation;
- a point `target` of the subset that is carried to `y`;
- a point `origin` of the subset from which every cocharacter `ν` of `S` has
  a step `ε · (ν ≫ torusHom)` with `0 < ε ≤ 1` inside the subset.

`nonempty_fixedTorusFacetData` constructs these data when `Θ` is finite, `i`
is fixed by every `θ t` and `y` is fixed by every `ρ t`. It starts from
`exists_thetaFixedPoint_translatedApartment_of_splitTorus`. It chooses a
cocharacter `ν₀` of `S` pairing nontrivially with every nonzero restriction
of the finitely many relative roots (`exists_pairings_ne_zero`). A short
step `b = δ · ν₀ + a` is fixed and changes no nonzero affine-root sign.
Hence every affine root vanishing at `b` has zero derivative on all the
directions of `S`, and each cocharacter admits a short step inside the facet
of `b`. The fixed points of this facet form the set `Ξ`. A common apartment
contains `g · b` and `y` (`commonApartments`). On the closure of the facet of
`b`, its coordinates differ from those of `g · B.S` by a normalizer element
`n` (`exists_normalizer_eq_on_translated_facetClosure`). The subset of the
data is the image of `Ξ` under `normalizerAffineEquiv n` together with the
coordinate of `y`. Its boundedness comes from boundedness of facets. The
torus map is `f ≫ σ_n`, and the conjugator is `h · n · g⁻¹`, where `h`
translates the common apartment.

This is the fixed-facet construction used in the argument of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §12.3.1(2), pp. 443–444. Here
the construction starts from a given split torus and uses a generic short
step instead of a maximal fixed facet.
