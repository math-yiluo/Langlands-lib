# The integral Weil restriction of the multiplicative group in split coordinates

Let `K = inertiaFixedField F` and `O = fixedFieldIntegers F` for a
nonarchimedean local field `F`. Let `L / K` be a finite Galois intermediate
field in `F^sep` and let `O_L` be its valuation ring. For a finite index type
`I`, the model of `Res_{(I → L)/K} 𝔾ₘ` used here is
`Res_{(I → O_L)/O} 𝔾ₘ`.

This is the product-algebra form of the integral Weil restriction in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma B.3.1
(printed p. 657, PDF p. 688). The coordinate comparison follows from the
Library's integral-point description for the Weil restriction and the
valuation criterion for units in `O_L`. The source and its use for the
torus Iwahori subgroup are described in the
[connected-image proof](../UnramifiedTorusIwahoriConnectedImageProof.md).

## Model and integral points

`piIntegersProjective` is the projectivity proof for the finite free
`O`-module `I → O_L`. The abbreviation `model` specializes the private
`coordinateModel`, which is `WeilGm.integralModel` for a fraction field
`K` of a domain `R`, a finite projective `R`-algebra `B₀`, and an
identification `K ⊗[R] B₀ ≃ₐ[K] (I → E)` for a finite field extension
`E / K`. The specialization uses `I → O_L`, `E = L` and `piTensorEquiv`.
Unfolding the abbreviation gives
`WeilGm.integralModel O K (I → O_L) (I → L) (piTensorEquiv F L I)`.

`mem_coordinateModel_integralPoints_iff` composes
`WeilGm.mem_integralModel_integralPoints_iff` with a coordinate test for
which elements of `I → E` are images of units of `B₀`. For `model`,
`piTensorEquiv_one` identifies the image of `1 ⊗ b` with the coordinatewise
inclusion of `b : I → O_L` in `I → L`. An included unit has valuation one in
each coordinate by `isUnit_integers_iff`. Conversely, coordinates of
valuation one lie in `O_L` and are units there. The inverse of
`MulEquiv.piUnits` assembles these units into a unit of `I → O_L`.

`mem_model_integralPoints_iff` applies the coordinate comparison to this
test. It identifies the integral points with rational points whose
corresponding units under `WeilGm.rationalUnitsEquiv` have valuation one in
every coordinate.
