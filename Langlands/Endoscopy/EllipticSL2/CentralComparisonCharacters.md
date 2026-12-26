# Character tests for simultaneous comparison with prescribed central sign

Consider the [two regular orbital equations](CentralComparison.md) over a
family of elliptic tori of SL₂, with independent Haar measures, pinning scales
and additive parameters. Suppose the prescribed genuine functions \(\phi_i\)
and auxiliary functions \(A_{i,\rho}\) are continuous. Define their section
coefficients from the genuine functions alone by

\[
 c_i(\theta)=\int_{T_i}\phi_i(\operatorname{rootSection}(z))\,\theta(z)\,dt_i(z).
\]

`sectionCoefficients_eq_genuine` identifies this with the root cover integral
against the genuine character corresponding to \(\theta\). The character occurs
directly in the product. `MatchedCharacterIntegrals` says that for every
continuous twist \(\rho\) and genuine character \(\xi\),

\[
 \int_{E_i^\times/F^\times} A_{i,\rho}(y)\,
       \operatorname{characterComparison}_\rho(\xi)(y)\,d\dot y
 =\int_{T_{i,\pm}} \phi_i(p)\,\xi(p)\,dp.
\]

The left integrand is the descended product. The [quotient and cover
measures](ComparisonMeasure.md) both come from \(dt_i\), with probability
on the sign kernel.

## The two criteria

`exists_realComparisonFamily_iff_characterComparison` and
`exists_padicComparisonFamily_iff_characterComparison` prescribe both orbital
transfers from a single group test of central sign \(\epsilon\), where
\(\epsilon^2=1\), with the regular stable integrals of an arbitrary reference
test. Existence is equivalent to the following conditions on the given inputs.

* The reference satisfies [the stable sign condition](StableSign.md).
* The coefficients satisfy `RealTransferCoefficients` or
  `PadicTransferCoefficients`. This means rapid decay in real weights or
  finite support at each p-adic torus, together with [compatibility under
  changes of generator](CharacterCompatibility.md) after division by the
  pinning and lambda factors.
* On the support of \(c_i\), the character satisfies
  \(\theta(-1)=\kappa_i(-1)\epsilon\).
* `MatchedCharacterIntegrals` holds at each index.

## Proof and origin

This derives a character criterion in the quadratic example of Kaletha's
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37,
pp. 74–75, using the comparison of *Covers of reductive groups and
functoriality*, Proposition 4.5.1 and Remark 4.5.2. For continuous inputs,
`matchedCharacterIntegrals_iff` uses [character separation](CharacterMatching.md)
to recover all auxiliary functions from the genuine one.
`regularComparisonData_iff_matchedCharacterIntegrals` uses regular density and
character separation on the ordinary torus to identify its function by its
section coefficients. Thus the two orbital equations for a fixed group test
amount to the matched integral condition and equality of the ordinary
coefficients with the prescribed section coefficients. Applying the
simultaneous character image results of `StableSign` proves both directions.
