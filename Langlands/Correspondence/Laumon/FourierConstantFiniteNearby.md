# Nearby cycles at the finite target of the constant Fourier input

Throughout, `k` is a finite field, `ℓ` is a prime different from the
characteristic of `k`, the coefficients are `E = Q̄ℓ` (in Lean, the ring object
`Profinite.padicAlgClRingObj ℓ` and the field `PadicAlgCl ℓ`), and
`ψ : k → E^×` is a nontrivial additive character, `ψ ≠ 1`. This is the
standing convention of Laumon (1987), (0.2), printed p. 134. The Fourier
transform is the rank-one transform of Définition (1.2.1.1), printed p. 141.

The proof of Laumon (1987), Proposition (2.5.3.1)(i), printed pp. 165–167,
opens on p. 166 with the transform of the constant sheaf on the affine line:
the skyscraper at the dual origin with twist `(−1)` and shift `[−1]`. In
particular, for `ψ ≠ 1` the arithmetic Fourier transform of the constant unit
vanishes on the punctured target line `𝔾_m`
(`isZero_arithmeticFourier_constant_punctured`, whose hypothesis is
`ψ ≠ 1`). This file deduces that the nearby cycles at the origin of the
finite-target complex of the transform of the shifted constant input vanish.

`isZero_finiteFourierTargetNearby_constantShift` takes the hypothesis
`hψ : ψ ≠ 1` and treats the unit shifted by `[1]`, the perverse normalization
of the constant input. `arithmeticFourierShiftOneIso` moves the shift outside
the transform, and restriction to `𝔾_m` commutes with the shift. The transform
of the shifted unit therefore also restricts to zero on `𝔾_m`.

The hypothesis `ψ ≠ 1` is essential. For `ψ = 1` the kernel is constant, and
the geometric generic fibre of the transform of the shifted constant input is
`RΓ_c(𝔸¹, E)[2] ≅ E(−1)`, which is nonzero.

The private lemma `puncturedEndToTrait_dualZero_comp_finiteTargetTrait`
checks on coordinate rings that the punctured trait at the end `0'`,
followed by the finite target trait at `0`, is the map
`puncturedEndToLine` to the line. That map factors through `𝔾_m`
(`IsOpenImmersion.lift_fac` with `range_puncturedEndToLine_subset`). The
derived composition isomorphisms show that the pullback of the target
complex to the punctured trait is zero. The identity-chart calculation
`isZero_identityChartNearbyCycles_of_isZero_punctured` then gives zero
nearby cycles.
`finiteFourierTargetNearbyConstantShiftIsoZero`, with the same hypotheses
including `ψ ≠ 1`, takes the resulting unique isomorphism with the zero
complex.
