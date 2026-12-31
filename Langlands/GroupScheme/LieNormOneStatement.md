# The Lie algebra of a reduced-norm-one group

Let $A$ be a finite-dimensional central simple algebra over a field $K$.
`CentralSimpleUnits.NormOneLieStatement` asks for a $K$-linear equivalence
from the tangent Lie algebra of the reduced-norm-one group to
$\ker(\operatorname{Trd}_{A/K})$. It specifies the map by requiring that
the dual-number point of a tangent vector $x$ is represented by
$1+\varepsilon\otimes e(x)$. In these coordinates the Lie bracket must be
the commutator $e(x)e(y)-e(y)e(x)$. There is no restriction on the
characteristic.

This is an internal comparison between two descriptions of the same
infinitesimal data. `CentralSimple.reducedNorm_one_add_smul_of_sq_zero`
identifies the linear term of the norm, and `Lie.commutator_dualLift`
expresses the tangent bracket using two square-zero directions. These
motivate the two requirements. In the setting of the Kottwitz sign,
`LocalAnisotropicSimplyConnectedClassificationStatement` describes certain
anisotropic factors by reduced-norm-one groups, while the `division` case
of `KottwitzHilbert.TraceDecomposition` uses the reduced-trace kernel.
The comparison relates the spaces on which the invariant forms have to
be computed. This module states the comparison.
