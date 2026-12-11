# Transfer of genuine characters to the imaginary-root cover

This module constructs the character in `IsImaginaryCoverTransfer`. If `Φ` and
`Φ₀` are positive systems and `ΦI ⊆ Φ₀`, it transfers a continuous unitary genuine
character on the `Φ`-cover to a continuous unitary genuine character on the
`ΦI`-cover. The construction is the algebraic part of the change to the
imaginary-root cover used for the Fourier coefficient of the invariant integral.

The character `η(h,z)/z` descends to the Cartan subgroup by
`rhoCoverCharacterToBase`. On that subgroup it is multiplied by the character
for the change from `Φ₀` to `Φ`, the positive square root of the modulus of the
root character product on `Φ₀ \ ΦI`, and the product of the phases of the real
roots in `Φ \ Φ₀`. A real root character takes real values, so its phase
`u/‖u‖` is its sign. Pullback to the `ΦI`-cover and multiplication by the second
coordinate gives genuineness and the specified transfer formula.

The two positive systems give compatible cover equations by
`prod_mul_prod_sdiff_sq`. Comparing the `Φ₀` and `ΦI` cover equations at a common
Cartan element gives `norm_rhoCoverSecond_eq_of_subset`. This identity makes the
phase in the transfer formula have modulus one, which proves unitarity.
