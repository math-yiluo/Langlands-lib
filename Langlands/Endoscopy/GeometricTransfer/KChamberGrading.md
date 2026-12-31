# Nested Levi restrictions and real geometric transfer

Mœglin–Waldspurger, vol. 1, I.5.9 (1)–(2), p. 139, compare the global
and local filtrations in the proof of I.5.7. The leading terms use
localized stable cuspidality as in I.5.5 (2), p. 130. This module gives
a sufficient condition on the nested restrictions of a real K-space
diagram and applies the comparison to the measured image and kernel.

## A single family of factorizations

Take `KDiagram.Chambers` for a prescribed stable semisimple class and
global `Layers` on that diagram. `LeviTower` specifies `CuspCharts` at
every extended coordinate, identifies their common restriction kernels
with the graded stable cuspidal subspaces, requires action stability and
requires cuspidality at the top to imply vanishing of the diagram's
proper restrictions.

For **each occurrence** of an extended coordinate, applying one more
proper restriction must factor through either an irrelevant restriction
or an occurrence of a pair of strictly higher degree. `Through` uses
an actual continuous comparison map with the regular row hypotheses of
`ArchOrbital.Restriction`. Its parameter map must send the prescribed
lower parameters into the parameter set of the intervening coordinate.
There is no requirement that two occurrences of the same pair come
from different elliptic data.

For a simultaneous tuple, read a proper pair through an occurrence,
which exists by coverage. In the leading degree a further restriction
vanishes since the intervening coordinate is either irrelevant or
already zero by degree. This proves `targetLeading`. For local tests,
`Through.germ` uses the parameter inclusion to descend the comparison
to the corresponding germ quotients. The comparison of global and
localized cuspidality from `KChamberCuspidal` now supplies the remaining
identity of `Layers.CuspGerms`. The resulting `filtration` uses the
global source grading, proper lifting and transfer comparison to extend
leading terms, and compatibility of the supported distributions to
average on the local spaces.

## Application

`LeviTower.decomposition` combines these results with the raw matching,
class and chamber data. It assumes compatibility on sampled target
coefficients, inversion on sampled source directions, cuspidal torus
descent and regular row presentations, global transfer comparison,
coverage, source grading, proper detection and proper lifting. The
tower and these hypotheses still require geometric verification.

The global leading term calculation gives the measured image via
`KDiagram.image_of_descent`. Sampled inversion gives injectivity of
localized test transfer and hence surjectivity of the transpose. The
local filtration and global image identify its kernel with the sum of
irrelevant inductions, inductions with zero average and differences of
inductions from a common invariant distribution. The result includes
the expansion over elliptic data and the measured pairing, as specified
by `KDiagram.Fibers.Decomposition`.
