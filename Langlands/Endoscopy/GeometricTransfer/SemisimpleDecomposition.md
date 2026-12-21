# The measured decomposition over semisimple sets

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.7–8 (pp. 134–138), prescribe a stable semisimple class on the source
and the corresponding unions of semisimple classes on the endoscopic spaces
and their Levis. This module proves the nonarchimedean decomposition under
geometric realization hypotheses and the simultaneous test statement of
I.4.11(i).

`SemisimpleSets` records the given sets on the source, each relevant pair
and each irrelevant Levi. The measured spaces in the conclusion use
`sourceOver` and `stableOver` from [SemisimpleSupport](SemisimpleSupport.md).
Their elements have geometric support over these sets, with the dual measure
line of the group downstairs. An empty union on a stable space gives the
zero coefficient space.

## Geometric hypotheses

`Realizes` uses [compatible local parameters](LocalParameters.md) with a
common subset $S$ of the parameter space. It requires agreement with the
prescribed sets on semisimple points, rational Jordan decompositions on
which the parameters ignore the unipotent component, and finite
representative data for the semisimple sets and centralizer unipotents.
For the decomposition, $S$ is finite and the parameter space is
zero-dimensional and Hausdorff. The results apply to any sets satisfying
these conditions. Constructing the parameters and identifying the sets
from an endoscopic correspondence are separate geometric inputs.

## Transfer and its kernel

`source_eq`, `stable_eq` and `auxiliary_eq` identify the geometric
coefficient spaces with support on the specified fibers. `sourceCoord`
and `familyCoord` apply these identifications in dual Haar coordinates.
For a matching map $L$, `transferGeom` transports the
[supported sum](MeasuredKernel.md) through the two equivalences.
`transferGeom_pairing` proves its transpose formula on measured tests.
The contractions separate points by surjectivity of the test coordinate
map and injectivity of the dual coordinate map. `transferGeom_unique`
therefore characterizes the map independently of the parameters and
representatives used to realize these same sets for a fixed $L$.

`relation` transports each of the three types of relation through the
family equivalence and the corresponding `leviCoord` in the domain.
`transferGeom_kernel` applies the family equivalence to both sides.
The image of the kernel is the kernel in parameter coordinates and the
image of each range is the corresponding range there, by surjectivity
of `leviCoord`. This includes the difference for two occurrences of a
pair in one datum.

Finally `decomposition` uses the existence, injectivity and image equality
from `NonarchimedeanStatement` to give surjectivity and the equality of the
kernel with the sum of these ranges. The theorem uses the descent laws,
a finite enumeration of the elliptic data, finite automorphism images
and a finite type of equations.
