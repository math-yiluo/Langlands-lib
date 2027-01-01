# Natural intertwiners and the action on the center

`Langlands.SmoothRep.CentralPullbackVanishingStatement` states the following
criterion. Take a topological group $G$ and a full subcategory of smooth
complex representations of finite group-algebra length, closed under
self-extensions. Let $e$ be a topological group automorphism. Suppose a
homomorphism $\chi:G\to (\mathbb C,+)$ with open kernel has
$\chi(ez)\ne\chi(z)$ for some central $z$. Then every natural transformation
from inclusion into smooth representations to pullback of that inclusion
by $e$ is zero. Pullback uses the action $g\mapsto\rho(eg)$ on the same
vector space. The automorphism need not preserve the subcategory.

The closure assumption means that for every object $X$ in the subcategory
and each short exact sequence $0\to X\to Y\to X\to 0$ of smooth
representations, $Y$ belongs to it as well. Exactness is
`SmoothRep.IsShortExact` on the actual intertwiners. No assumption excludes
individual objects isomorphic to their pullback.

## Origin

This internal statement isolates a way to check the natural-transformation
hypothesis of the two-layer boundary calculation for a self-associated
Levi. It uses the same-carrier `SmoothRep.pullbackFunctor` of
`Langlands.Representation.CompactCoefficient.GroupTransport`. Its motivation
is that naturality for the action of $z$ and equivariance force all image
vectors to be fixed by $y=(ez)z^{-1}$. The self-extension with action

$$ (v,w)\longmapsto (\rho(g)v,\rho(g)w+\chi(g)\rho(g)v) $$

allows one to test that fixed-vector condition successively against powers
of $\rho(y)-1$. The condition $\chi(y)\ne 0$ makes the off-diagonal entry
nonzero as a scalar multiple of $\rho(y)$ on every nonzero object. This
module states the vanishing criterion only.
