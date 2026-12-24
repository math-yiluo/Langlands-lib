# Directional derivatives on the imaginary height torus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.7–8, pp. 951–952, use rapid decrease of height
coefficients and smoothness in the imaginary parameter. This module
proves the decay implication for `TorusSmooth` and `RapidlyDecreasing`
from `Local.Schwartz.FourierSeries`. The intended application is the
local estimate in Arthur, *A stable trace formula III*, proof of
Lemma 4.3, pp. 56–58.

Let $\Lambda$ be a full lattice in $V$ and let $\sigma$ be Haar
probability on `RealTorus` $\Lambda$. Write $[l]$ for the class of a
real linear form on $V$. Define
$$
 D_lF(t)=\left.\frac{d}{du}F([ul]+t)\right|_{u=0}.
$$
This is `heightDerivative`. A basis from `FullLattice` gives coordinates
on the real dual by evaluation on the basis vectors. Their continuity
for the topology of pointwise convergence lets `continuous_of_torusSmooth`
deduce continuity from the smooth lift in the dual basis. Adjoining $l$
to any finite family of forms gives a jointly smooth lift. Its derivative
in the added coordinate gives `smooth_heightDerivative`.

With the negative phase in `torusCoefficient`, translation by $[ul]$
in the argument of $F$ multiplies the coefficient at $x$ by
$\exp(iu l(x))$. The derivative under the integral is bounded by
the supremum of $|D_lF|$ on the compact torus because the phase has
norm one. Differentiating at zero gives `heightDerivative_coefficient`,
$$
 \widehat{D_lF}(x)=i l(x)\widehat F(x).
$$
Induction on $k$ bounds $|l(x)|^k|\widehat F(x)|$ uniformly in $x$,
starting from boundedness of $F$. `rapid_weightedFourier` applies this
to the smooth imaginary restriction in `IsWeightedFourier`. It uses
neither the rationality of the extension nor a Fourier inversion formula.
