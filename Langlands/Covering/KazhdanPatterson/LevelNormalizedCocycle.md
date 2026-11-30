# Cocycle coordinates adapted to a homomorphic splitting

Given a normalized central cocycle \(\sigma\) and a homomorphism \(s\)
from a subgroup \(K\) to the extension, take the coefficient of the lift as a cochain \(b\) on \(K\) and
extend it by one. The corrected cocycle is
\(\sigma(g,h)b(g)b(h)/b(gh)\). Its extra factor satisfies the cocycle
identity by cancellation. The definitions use only the cochain read
from \(s\). When \(s\) projects to the inclusion of \(K\), so that it is
a homomorphic lift of \(K\), the correction makes the cocycle
identically one on \(K\) (`levelNormalizedCocycle_one_of_mem`), because
the lift is a homomorphism.

`levelNormalizationEquiv` multiplies the coefficient of each element
in the adapted coordinates by the cochain value at its base point.
It fixes the base and central coefficients and sends the distinguished
section on \(K\) to the prescribed lift, again when \(s\) projects to
the inclusion.
`RestrictedProductCocycleData.ofLevelSplittings` uses these adapted
coordinates to construct the restricted-product cocycle data from a
family of local splittings, each assumed to project to the inclusion
of its level.

Kazhdan and Patterson, *Metaplectic forms*, §0.1, Proposition 0.1.2
and the subsequent splitting cochain, printed pp. 42–43 (PDF pp. 9–10),
use a cochain multiplying the chosen section to obtain a lift.
Section 0.2, printed pp. 49–50 (PDF pp. 16–17), uses those lifted levels
in the adelic construction. The arithmetic existence of the lift is
an input to the coordinate change here.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
