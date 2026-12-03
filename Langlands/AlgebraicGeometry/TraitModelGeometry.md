# Geometry of models over the spectrum of a domain

Let `O` be a domain with fraction field `K`, `f : 𝒳 ⟶ Spec O` a morphism of
schemes, and `X` its generic fibre, given as a pullback square
`IsPullback j p f (Spec.map (algebraMap O K))` with `j : X ⟶ 𝒳` and
`p : X ⟶ Spec K`.

## Results in `TraitModel`

* `isLocallyPreirreducible_of_stalk_isDomain`: a locally Noetherian scheme
  whose stalks are domains is locally preirreducible. Around a point, take a
  Noetherian affine open neighbourhood; the irreducible component of the point
  in it is open (the Library's
  `isOpen_irreducibleComponent_of_stalk_isDomain`), and its image is an open
  irreducible neighbourhood.
* `specMap_fractionRing_mem_of_isOpen`: the image of the point of `Spec K`,
  the generic point `(0)` of `Spec O`, lies in every nonempty open subset of
  `Spec O`, because it specializes to every point.
* `dense_range_of_isPullback`: if `f` is universally open, the generic fibre is
  dense in `𝒳`. The image under `f` of a nonempty open `W ⊆ 𝒳` is open and
  nonempty, so it contains the generic point, and the description of points of
  a fibre product (`Scheme.Pullback.exists_preimage_pullback`) gives a point
  of `X` mapping into `W`.
* `irreducibleSpace_of_isPullback`: if moreover `𝒳` is locally Noetherian with
  domain stalks and `X` is connected, then `𝒳` is irreducible. The closure of
  the connected dense image of `X` is `𝒳`, so `𝒳` is connected, and a connected
  locally preirreducible space is irreducible.

Smooth morphisms are flat and locally of finite presentation, hence universally
open, which is how `TraitModelTorsor` applies these results.

## Localizations of Dedekind domains

For a nonzero prime `v` of a Dedekind domain `R` with fraction field `K`, the
valuation subring `v.valuationSubringAtPrime K` is the localization of `R` at
`v`.

* `isDiscreteValuationRing_valuationSubringAtPrime`: it is a discrete
  valuation ring (Mathlib's
  `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`).
* `isOpenImmersion_valuationSubringAtPrime_generic`: the map from `Spec K` to
  its spectrum is an open immersion (the Library's
  `isOpenImmersion_spec_fractionRing_of_dvr`).
* `isUnit_algebraMap_valuationSubringAtPrime`: elements of `R` outside `v`
  become units in it.

## Origin

These are standard facts, proved here in the form needed for models over
discrete valuation rings: the density of the generic fibre of a flat model of
finite presentation over a domain, and the irreducibility of a connected
locally Noetherian scheme whose local rings are domains. Flat morphisms
locally of finite presentation are universally open by EGA IV₂, Théorème
2.4.6 (printed p. 20, source `grothendieck-dieudonne-ega-iv2-1965`).
