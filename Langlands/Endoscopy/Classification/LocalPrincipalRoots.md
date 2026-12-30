# Recovering the chart roots from the Haar measures

This calculation supplies the normalizations in the
[principal trace formulas](LocalPrincipalTrace.md).
For `Descent` with involutive ambient twist $\theta$ and Levi inclusion
$i$, the automorphism `adU m` of the radical is

$$u\longmapsto i(m)\theta(u)i(m)^{-1}.$$

`Descent.ad_val` verifies this equality by the left chart of the twisted
space. At $m=1$ the automorphism squares to the identity.
`Descent.ad_one` applies `mulEquivHaarChar_eq_one_of_involutive` from
[InvolutiveHaarCharacter](../../Analysis/Local/InvolutiveHaarCharacter.md)
to show that its Haar character is one.

By the chart's `modulus` field, the image measure under `adU m` is
$\mathrm{root}(m)^{-2}\,du$. The Haar character times this image measure
is $du$. `Descent.root_sq` compares the two multiples using
`Measure.haarScalarFactor`. Second countability and local compactness give
the regularity used in this argument.

`Descent.root_eq` transports the radical to the subgroup in the
representation coordinates. The chart automorphism factors as the
involution followed by the transported normalizer conjugation. Haar
characters multiply under composition and are invariant under this
transport. Taking the positive square root identifies the chart root
with `HaarModulus.closedHalfCharacter`.

The ordinary application uses the identity equivalence. The GL application
uses the target identification, the actual block radical, and
`generalLinearModulusCompatibility` with `generalLeviModulus_eq` to
identify the character with the block half modulus. Second countability
on GL and on the product of the diagonal blocks transports along the
respective homeomorphisms. `PrincipalData.traceCharts` assembles these
facts with second countability of the connected group, involutivity of
the twist and the ordinary radical hypotheses.
