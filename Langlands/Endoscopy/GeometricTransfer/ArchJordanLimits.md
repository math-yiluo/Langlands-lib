# Semisimple support from limits of invariant parameters

This is a support criterion for the archimedean coefficient functionals
in the setting of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.5.2. It applies to rays on the invariant,
auxiliary and stable quotients. A ray already includes smooth extensions
of its evaluations and continuity of its coefficient functionals.

`ArchIntegrals.SupportParameter α O τ s` means that \(\tau\) is continuous,
is constant on geometric twisted conjugacy classes, and satisfies
\[
 \tau^{-1}(s)=\operatorname{overSemisimple}(\alpha,O).
\]
`of_jordan` reduces the last condition for a Jordan parameter to a
membership test on semisimple points. `central` and `central_finite`
construct such parameters at a geometrically fixed semisimple origin
from `CharacteristicSupport`. The second uses the lower characteristic
coefficients of one closed matrix embedding and \(s=\{0\}\).

Suppose the parameter space is Hausdorff and the regular row parameters
eventually belong to every neighborhood of \(s\) as the ray variable
tends to zero from above. For auxiliary and stable rows take the
parameter of the projected point. `ArchTest.Space.over_of_parameter`
uses compactness of the projected support of each test. For a test
supported away from the required fiber, the image of that projected
support under \(\tau\) is closed and misses \(s\). The row parameters
eventually avoid the image, so the test vanishes on the corresponding
fibers. The argument works without compactness of \(s\) or convergence
of the row points.

For the invariant integral, rational twisted conjugacy implies geometric
conjugacy by extension of scalars. For each auxiliary integral, projection
commutes with rational twisted conjugation. In the stable sum, each
representative projects to a geometric conjugate of the projected row
point by `Auxiliary.geometric_project`. These identities put every term
on the indicated fiber. Eventual vanishing of the evaluations gives
vanishing of each coefficient by `ArchOrbital.Ray.supported`.

Consequently `read_stable` gives membership in `stableOver`. For
`read_source` and `read_auxiliary`, `OrbitRepresentatives` supplies the
additional finite rational orbit cover required by `sourceOver` and
`auxiliaryOver`. The underlying support bounds `invariant_over` and
`auxiliary_over` hold independently of this cover.
