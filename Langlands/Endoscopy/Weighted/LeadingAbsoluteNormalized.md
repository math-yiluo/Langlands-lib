# The leading absolute statement for charts normalized by words

`leadingAbsolute_of_normalized` proves `LeadingAbsoluteNormalizedStatement`
from the module `LeadingNormalizedSupport`. It assumes `LeadingAbsoluteStatement`
for charts satisfying `FromWords` and obtains its conclusion for a chart $C$
on the roots $R$ normalized by ambient words (`Chart.NormalizedBy`), provided
the order of the Weyl group of $C$ is invertible in the residue field.

Let $Z_0$, $X_0$, $d$, $Z$ form a `LeadingPair` on $R$. Let $g$ be a geometric
point such that $g^{-1}$ moves the toral vector of $Z_0+X_0$ into the split
bound of $C$ at $v$ and depth $d$. Then there is a geometric point $h$ that
fixes the toral vector of $Z_0$ and has $h^{-1}g$ in `C.splitStabilizer v`.

## Proof

The invertibility of the order of the Weyl group in the residue field passes to
the separable closure (`isUnit_natCast_separableClosure`). This gives Kostant
root maps $m$ with unit coefficients for the pinning of $C$
(`PinnedOrbit.rootMaps`). `Chart.reflectionScaling_of_normalizedBy`
(`NormalizedReflectionScaling`) proves `Chart.ReflectionScaling C m`. Then
`leadingAbsolute_of_reflectionScaling` (`NormalizedWordScaling`) gives the
conclusion.
