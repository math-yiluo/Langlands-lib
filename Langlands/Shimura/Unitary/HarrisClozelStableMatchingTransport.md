# Stable fibre matching under isomorphisms of local data

The module `Langlands.Shimura.Unitary.HarrisClozelStableMatchingTransport` (namespace
`Langlands.Shimura.HarrisClozel`) proves that the stable matching predicate
`IsStableFibreMatching` (module `HarrisClozelAbstractStableMatching`) is carried along
isomorphisms of local data. If `eG : G ≃ₜ* G₂` and `eH : H ≃ₜ* H₂` carry the data `(θ, p, j)` to
`(θ₂, p₂, j₂)`, and `φ₂ ∘ eG` and `f₂ ∘ eH` match stably for the first data, then `φ₂` and `f₂`
match stably for the second data with the image measures.

## Setting

The two local data are those of `IsStableFibreMatching`: groups `G`, `H` with an endomorphism
`θ : G →* G`, a point `p : G` and a homomorphism `j : H →* G`, and likewise `G₂`, `H₂`, `θ₂`,
`p₂`, `j₂`. All four groups are topological groups with their Borel σ-algebras. The
isomorphisms of topological groups `eG : G ≃ₜ* G₂` and `eH : H ≃ₜ* H₂` satisfy

- `hθe : ∀ x, eG (θ x) = θ₂ (eG x)`,
- `hpe : eG p = p₂`,
- `hje : ∀ u, eG (j u) = j₂ (eH u)`.

The structural hypotheses of `IsStableFibreMatching` for the second data (`hθ₂`, `hp₂`, `hC₂`,
`hj₂`, `hrange₂`, `hjθ₂`) are taken as arguments.

## Definitions

- `mapConjugacyRepresentatives e he hX r`: for a group isomorphism `e : G ≃* G₂` with
  `e (θ x) = θ₂ (e x)` and sets `X ⊆ G`, `X₂ ⊆ G₂` with `x ∈ X ↔ e x ∈ X₂`, the representatives
  `r` of the `θ`-twisted classes of `X` give representatives of the `θ₂`-twisted classes of `X₂`
  with the same count and `rep k = e (r.rep k)` (`mapConjugacyRepresentatives_count`,
  `mapConjugacyRepresentatives_rep`).
- `mapFibreRepresentatives e he hp rD`: the case `X = twistedNormFibre θ p`,
  `X₂ = twistedNormFibre θ₂ p₂`, for `hp : e p = p₂`.
- `mapStableRepresentatives eG eH hje hp rU`: the case of the identity twists,
  `X = conjugateStableSet j p` and `X₂ = conjugateStableSet j₂ p₂`, carried by `eH`.

## Results

- `mem_twistedNormFibre_map_iff e he hp y : y ∈ twistedNormFibre θ p ↔ e y ∈ twistedNormFibre θ₂ p₂`.
- `mem_conjugateStableSet_map_iff eG eH hje hp u :
  u ∈ conjugateStableSet j p ↔ eH u ∈ conjugateStableSet j₂ p₂`.
- `mapStableRepresentatives_conj eG eH hje hp rU gU hgU l`: if `j (rU.rep l) = (gU l)⁻¹ p (gU l)`
  for all `l`, then the carried representatives satisfy
  `j₂ (rep l) = (eG (gU l))⁻¹ p₂ (eG (gU l))`.
- `IsStableFibreMatching.map eG eH hθe hpe hje hθ₂ hp₂ hC₂ hj₂ hrange₂ hjθ₂ h`: from
  `h : IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU mG mG' (φ₂ ∘ eG) (f₂ ∘ eH)`
  it concludes stable matching of `φ₂` and `f₂` for the second data at the base point `eG y₀`,
  with the representatives `mapFibreRepresentatives … rD` and `mapStableRepresentatives … rU`,
  the conjugating elements `l ↦ eG (gU l)` and the measures `Measure.map eG mG`,
  `Measure.map eH mG'`. No topological hypotheses beyond those of the setting are needed.
- `IsStableFibreMatching.of_equiv hθc₂ eG eH hθe hpe hje hθ₂ … hjθ₂ h hy₂ rD₂ rU₂ gU₂ hgU₂`: if
  moreover `mG` and `mG'` are Haar measures, `θ₂` is continuous, `G₂` is Hausdorff, locally
  compact and second countable, and multiplication on `H₂` is measurable, then `φ₂` and `f₂`
  match stably for the second data with the measures `Measure.map eG mG`, `Measure.map eH mG'`,
  for every base point `y₂` of the fibre of `p₂`, all representatives `rD₂`, `rU₂` and all
  conjugating elements `gU₂`.

## Proofs

`mapConjugacyRepresentatives`: a point `x` of `X₂` is `e` of the point `e.symm x` of `X`, which is
twisted conjugate by some `g` to a representative; applying `e` and `hθe`, `x` is twisted conjugate
by `e g` to the carried representative. If two carried representatives are twisted conjugate by
`g`, the original ones are twisted conjugate by `e.symm g`, so they are equal.

`mem_twistedNormFibre_map_iff`: `e y · θ₂ (e y) = e (y θ y)`, and `e` is injective.
`mem_conjugateStableSet_map_iff`: a conjugating element `g` for `u` gives `eG g` for `eH u`, using
`hje` and `hpe`; conversely `eG.symm g`. `mapStableRepresentatives_conj` applies `eG` to `hgU l`.

`IsStableFibreMatching.map`. Let `mC₂` be a right-invariant Haar measure on the twisted
centralizer of `eG y₀`, `ν₂ k` quotient measures compatible with `Measure.map eG mG` and the
transported `mC₂`, and `ν₂' l` quotient measures compatible with `Measure.map eH mG'` and the image
of `mC₂` under `fibreCentralizerConjEquiv` at the carried representative `eH (rU.rep l)`.

1. `e₀ = twistedCentralizerEquiv eG θ θ₂ hθe y₀` (Library, module `TwistedOrbitalEquiv`) is the
   restriction of `eG` to the twisted centralizers. Put `mC = Measure.map e₀.symm mC₂`; it is a
   right-invariant Haar measure (`ContinuousMulEquiv.isHaarMeasure_map`, `isMulRightInvariant_map`).
2. With `eQ k = twistedOrbitQuotientEquiv eG θ θ₂ hθe (rD.rep k)` and the same for `eH` and the
   identity twists at `rU.rep l`, put `ν k = Measure.map (eQ k).symm (ν₂ k)` and
   `ν' l = Measure.map (eQ' l).symm (ν₂' l)`. Then `Measure.map (eQ k) (ν k) = ν₂ k`.
3. Compatibility on the division side: the Library's `isCompatible_map_equiv` (module
   `QuotientMeasureEquiv`) applied to `eG.symm`, the inverse of the centralizer restriction at
   `rD.rep k` and `(eQ k).symm` turns the compatibility of `ν₂ k` into compatibility of `ν k` with
   `Measure.map eG.symm (Measure.map eG mG) = mG` and the image of the transported `mC₂`. Writing
   both transports as images (`transportOrbitSubgroupMeasure_eq_map`), this image measure is the
   transport of `mC` to the twisted centralizer of `rD.rep k`, since both maps send `z` to
   `eG.symm z`; `isCompatible_of_measure_eq` concludes.
4. Compatibility on the unitary side: the same argument with `eH.symm`. The two maps from the
   twisted centralizer of `eG y₀` to that of `rU.rep l` agree because, after `j` and `eG`, both
   send `z` to `(eG (gU l))⁻¹ z (eG (gU l))` (`fibreCentralizerConjEquiv_apply`, `hje`).
5. The hypothesis `h` at `mC`, `ν`, `ν'` gives the equality of the sums for `φ₂ ∘ eG` and
   `f₂ ∘ eH`. The Library's `integrable_and_twistedOrbitalIntegral_map_equiv` rewrites each twisted
   orbital integral of `φ₂ ∘ eG` at `rD.rep k` for `ν k` as that of `φ₂` at `eG (rD.rep k)` for
   `Measure.map (eQ k) (ν k) = ν₂ k`, and likewise on the unitary side.

`IsStableFibreMatching.of_equiv`: the image measures are Haar measures
(`ContinuousMulEquiv.isHaarMeasure_map`); `IsStableFibreMatching.map` followed by
`IsStableFibreMatching.of_representatives` (module `HarrisClozelAbstractStableMatching`) changes
the base point and the representatives.

## Scope

- Only the direction from the first data to the second is stated; the converse is the same
  theorem for `eG.symm` and `eH.symm`.
- No matching for specific functions is proved here.

## Origin

Clozel (1991, §4.3, (4.14), printed p. 125) defines the stable twisted orbital integral as the sum
of twisted orbital integrals over the twisted classes with a given norm, and Clozel (1991, §4.4,
(4.15)(i), printed p. 125) calls local functions associated when these equal the stable orbital
integrals on the unitary group. `IsStableFibreMatching` models this equality for abstract local
data. Its invariance under isomorphisms of local data is a derived result about this predicate,
used to compare the local data of the Harris division datum with concrete models; Clozel does not
state it separately. The proof uses the Library's change of variables for twisted orbital
integrals (module `TwistedOrbitalEquiv`) and for compatible quotient measures (module
`QuotientMeasureEquiv`).
