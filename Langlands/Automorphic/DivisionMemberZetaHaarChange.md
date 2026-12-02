# Change of additive Haar measure in a local zeta pair

`divisionMemberZetaHaarChange` proves `DivisionMemberZetaHaarChangeStatement`.
It applies at a finite place `w` of a number field `E` to a finite-dimensional
`E`-algebra `A` whose unit group scheme satisfies the connected reductivity
hypothesis of `IsMemberZetaPair`. Fix the degree parameter `n`, the character
`ψ`, the submodule `T` of `L²([G'])`, and additive Haar measures `meas` and
`meas'` on `E_w ⊗[E] A`.

The theorem gives a positive scalar `b` with `meas' = b • meas`. If `R`, `R'`
satisfy `IsMemberZetaPair` for `meas`, then `C(b) R`, `C(b²) R'` satisfy
`IsMemberZetaPair` for `meas'`. Here `C` is the inclusion of constants into the
field of rational functions.

## Lean proof

A basis of `E_w ⊗[E] A` over `E_w` gives a homeomorphism with a finite product
of copies of `E_w` by `FiniteAlgebraUnits.exists_coordinateHomeomorph`. The proof
transfers local compactness and second countability along that homeomorphism
and uses `Measure.isAddLeftInvariant_eq_smul` for the Borel measures in the
module topology. The Haar scalar is positive by
`Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`.

The proof keeps the Schwartz–Bruhat function `Φ` and coefficient `f` from
the original pair. It scales the integrand by the scalar multiplying `Φ` and
uses `Integrable.const_mul` and `Integrable.smul_measure_nnreal` to preserve
integrability on the original right half-plane. The integral is multiplied by
both the function scalar and the measure scalar, so
`RankinSelberg.hasRationalContinuation_const_mul` gives the scaled
continuation and its denominator condition. For the direct integral only
the measure scales. For the dual integral `integral_smul_nnreal_measure`
first multiplies `simpleFourier ψ n meas Φ` by `b`, and integration with
`meas'` supplies the second factor of `b`.

The scaling is derived from the definitions of the integral and Fourier
transform in `DivisionMemberGammaFactor`, which use the normalization of
Godement and Jacquet, *Zeta Functions of Simple Algebras*, 1972, §3,
printed pp. 29–31.
