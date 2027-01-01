# One central level for all imaginary twists

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.2.6, printed p. 336, use the central character on a compact subgroup
to show that only finitely many compact characters contribute to (1).
`InductionLevelStatement` gives the uniform kernel used in this argument
for the normalized p-adic induction of `WeightedPadic.TwistedInduction`.

Over a non-archimedean local field take a source Levi chart $L$, additive
coordinates $e$ on the Levi height image, a `TemperedOmega` representation
$τ$ and compact picture identifications $R_t$ which preserve restriction to
$K$. Suppose the admissible actions $P$ satisfy `Induces` for these
identifications. Then for every compact open subgroup $C$ containing $K$,
$P_t(x)=P_0(x)$ for every $x\in C$ and every imaginary parameter $t$.
There is a compact open subgroup of the centre of the ambient group of
rational points acting trivially at all parameters.

This derived version uses finite length of the induced representation at
zero. It works without scalar action of the centre on the whole inducing
space. The normalized covariance uses the root ratio and the phase of the
Levi height, as in `inducingFactor`. The conclusion supplies the `central`
field of `TwistAxes.InducingModel` for this compact picture.
