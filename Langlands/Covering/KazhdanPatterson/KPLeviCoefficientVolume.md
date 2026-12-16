# Volume terms for semisimple Levi coefficients

`KPVolumePair p Γ Δ S T a b` expresses a normalization of two complex
numbers by finite quotient volumes. It requires Borel measures on $S,T$
related by the pushforward under $p|_S$, together with compatible finite
measures on $(\Gamma\cap S)\backslash S$ and $(\Delta\cap T)\backslash T$
using counting measure on the discrete subgroups. The numbers are the two
total masses embedded in $\mathbb C$. Given a proper projection of the
ambient groups, closed subgroups and the injectivity and image conditions
on the rational points, `KPVolumePair.eq` applies
`kpTrace_centralizer_covolume` and then passes to complex scalars.

`KPTraceCoverData.CoefficientVolumes` puts the ordinary coefficient first
and the covering coefficient second. The underlying projection runs from the
cover of the adeles to the linear group. It compares the centralizer of the
lift of the semisimple part of $x^n$ with that of the semisimple part of $x$,
both restricted by the determinant norm of each Levi block.

`coefficientVolumes_eq` proves equality for primary blocks, in rank greater
than one under `KPMezoAssumptionOne`. The diagonal rational matrix group is
discrete by mapping its entries to the discrete principal adeles. The
projection is injective on the rational lift, which is therefore discrete
as well. The projection is proper by `kpNumberFieldAdelicProjection_isProperMap`.
The inverse image and rational intersection identities in
`KPLeviCoefficientCentralizer` supply the remaining hypotheses of the volume
comparison. This result assumes the two finite volume formulas and measure
normalization. It does not establish their occurrence in a trace formula.
