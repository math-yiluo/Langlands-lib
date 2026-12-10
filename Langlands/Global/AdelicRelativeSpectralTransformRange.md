# The range of the relative spectral transform

This module supplies the range clause of `RelativeSpectralTransformStatement`. The range of
the isometry `Ē` is `parabolicSpectrum` of each `P i`, the closed span in `L²([G])` of the
relative wave packets of `P i` (Getz–Hahn 2024, Theorem 10.5.1; Arthur 2005, Theorem 7.2(b)).
There are three steps.

1. Every single-generator wave packet is the transform of a smooth compactly supported
   Weyl-compatible family, its symmetrization.
2. The transform of a smooth compactly supported family is a finite sum of single-generator
   wave packets.
3. The abstract lemma `range_eq_parabolicSpectrum_of_core` combines both with the association
   of the `P i` (`relativeWavePacketAssociation`).

## Auxiliary results

- `exists_relativeWeylCoordinate_linearEquiv`: the coordinate form `τ` of `λ ↦ wλ` on the
  relative parameters is a linear isomorphism.
- `contDiff_comp_imaginaryParameter_relative`: a function meromorphic in coordinates whose
  domain of holomorphy `D` contains the imaginary axis (`IsMeromorphicInCoordinatesOn coeff D`,
  so `coeff` is holomorphic on `D`) is smooth along the imaginary relative parameters
  `y ↦ i er(y)`. The lemma uses holomorphy on `D`, not mere meromorphy: a meromorphic
  function may have a pole on the imaginary axis (for example `1/z`), and then its restriction
  to the axis is not even continuous.
- `isFiniteMeasureOnCompacts_spectralMeasure`, `integrable_spectralMeasure_of_continuous`:
  continuous compactly supported functions are integrable for `spectralMeasure`.
- `exists_integral_comp_linearEquiv`: a linear change of coordinates `L` multiplies integrals
  for `spectralMeasure` by `|det L|`.
- `coeFn_sum_ae`: the class of a finite sum in `L²` is almost everywhere the sum of
  representatives.
- `isRelativeWavePacket_single`: a single-generator packet
  `g ↦ ∫ c(x) E(i er(x))(g) dx` is a relative wave packet (`IsRelativeWavePacket`).
- `exists_wavePacket_coordinates`: a relative wave packet, given in any coordinates of
  `(𝔞_M^G)^*`, is a finite sum of single-generator packets in the coordinates `er`. This is the
  change of variables of `exists_integral_comp_linearEquiv`.

## Symmetrized wave packets

Fix `i₀`, a square-integrable inducing form `v` of `P i₀`, a smooth compactly supported `c` on
the relative parameters of `P i₀`, and an Eisenstein continuation `E` of `v`. The
symmetrization of `c • [v]` is the family

`Φ_i(y) = κ⁻¹ ∑_{t ∈ T i₀ i} c(τ_t⁻¹ y) • M(w_t, i er(τ_t⁻¹ y)) [v]`.

- `exists_relativeSymmetrizedComponent`: each component `Φ_i` is a finite combination
  `∑_q c'_q(y) • [ψ_q]` of square-integrable inducing forms `ψ_q` of `P i`, with smooth
  compactly supported coefficients. The operators `M(w, λ)` act on `[v]` by the expansion of
  `IsImaginaryIntertwiningOperator`
  (`map_eq_sum_smul_toLp_of_isImaginaryIntertwiningOperator`, with
  `intertwiningSquareIntegrableExpansion`). Its transform is `|T i₀ i|` times the packet of
  `(c, E)`. This follows from the functional equation `E(v, λ) = ∑_q coeff_q(λ) E(ψ_q, wλ)`
  (`eisensteinFunctionalEquation`) and the substitution `y = τ_t x`, which preserves Lebesgue
  measure.
- `exists_relativeSymmetrizedWavePacket`: `Φ` is Weyl compatible
  (`relativeSymmetricFamilySpace`). This follows from the composition of Weyl maps
  (`weylParameter_comp`, `realWeylParameter_eq_comp_of_weylParameter`) and the cocycle relation
  of the intertwining operators (`map_comp_of_isImaginaryIntertwiningOperator`, from
  `intertwiningCocycle` and `intertwiningRepresentativeIndependence`). Its relative transform
  `relativeTransformSum` is the single-generator packet `∫ c(x) E(i er_{i₀}(x)) dx`. The
  components contribute `∑_i |T i₀ i| / n_i = 1` times the packet (`sum_card_row_div_eq_one`).

## The transform as a sum of packets

`relativeTransformSum_eq_sum`: for a smooth compactly supported family with coefficients `c` and
continuations `E`, the transform is
`∑ i, ∑ j, ∫ n_i⁻¹ κ c i j(z) E_{ij}(i er_i(z)) d(spectralMeasure)`, a finite sum of
single-generator packets.

## The range of an abstract transform

`range_eq_parabolicSpectrum_of_core`: let `V` be a subspace of an inner product space and
`Ē : V → L²([G])` a linear isometry with closed range. Let `Sm ⊆ V` span a dense subspace, and
assume:

- `hcore`: every single-generator packet of every `P i` in the coordinates `er i` is `Ē x` for
  some `x`;
- `hsm`: for `x ∈ Sm`, `Ē x` is a finite sum of such packets.

Assume also that the `P i` are pairwise associate (`hW`). Then for each `i₀` the range of `Ē`
is `parabolicSpectrum` of `P i₀`.

- Range in `parabolicSpectrum`: for `x ∈ Sm`, each packet of `P i` in the sum of `hsm` is the
  image of some `x'` by `hcore`. By association these packets lie in `parabolicSpectrum` of
  `P i₀` (`relativeWavePacketAssociation`). The preimage of this closed subspace is closed and
  contains `Sm`, hence everything.
- `parabolicSpectrum` in the range: the range is closed, so it suffices that every relative
  wave packet of `P i₀` lies in it. By `exists_wavePacket_coordinates` such a packet is a finite
  sum of single-generator packets in the coordinates `er i₀`, each of which lies in the range
  by `hcore`.
