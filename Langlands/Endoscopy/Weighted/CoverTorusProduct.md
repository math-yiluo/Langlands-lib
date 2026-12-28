# Compact product on a regular class

For the covering construction of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §4.4, pp. 144–146, a regular class has an
original stabilizer and a comparison with the simply connected cover.
Here the mass factor in `CoverClassMass` is computed on compact groups
from a reduction of the central covering.

Let \(U\) be the ambient image of the largest compact subgroup of the
stabilizer of the class representative \(Y\). Let \(j\) denote the map
from the cover and \(z\) the central torus with integral subgroup \(W\).
Central points stabilize \(Y\). The image \(z(W)\) is compact, and as a
subgroup of the closed stabilizer it is still compact. Maximality gives
\(z(W)\subseteq U\). Thus `ClassChart.torusProduct` is defined by
\[
 p:W\times j^{-1}U\longrightarrow U,\qquad (a,b)\longmapsto z(a)j(b).
\]
Its domain is compact. Indeed the integral subgroup of the upper model
is the full preimage of the integral subgroup in the centralizer, so
`compact_preimage_of_level` applies to \(U\).

`torusProduct_mass` uses the quotient by the image of \(j\) and
`CoverReduction.compactProduct_mass` to show that \(p\) has finite
kernel and finite image index and that
\[
 \operatorname{classMass}=\frac{|\ker p|}{[U:\operatorname{im}p]} .
\]
In particular `classMass_pos` needs no choice of measures on the cover.
It chooses an integral torus model, obtains the reduction from
`coverReduction_proof` at the bound of the centralizer point, and uses
positivity of this ratio. The measure interpretation with compatible
Haar measures remains the one in `NormalizedAt.class_mass`.
