# Trace slices and the affine projection of weighted coefficients

`SpectralSupportLaws` relates the two support laws of Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2, §6.4
(4) and (6), pp. 132–134, to the height torsors of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.6, pp. 197–198. It supplies the spectral multiplier
used for II.1.7(1), p. 198.

The relative height of $j(m)$ is $p(e(\tilde H_Y(m)))$ in the
notation of `SpectralSupport`. There is a continuous homomorphism
$d$ from the ambient imaginary torus to the Levi imaginary torus
with $\operatorname{phase}_x(d t)=\operatorname{phase}_{p(x)}(t)$.
No surjectivity of the lattice projection is required.

When `RealizesTraces` holds, the trace coefficients obey (4).
For every almost compact class $q$, every index $i$ and every
original Levi height $y$ one has

$$
 \int \operatorname{phase}_{-e(y)}(t)\,
    \operatorname{tr}(\pi_{i,t},q_y)\,d\sigma(t)
 =\operatorname{tr}(\pi_i,q_y).
$$

The right side is `Schwartz.classCoefficient` on the compact
component $q_y$. Thus `Matches` can be tested against the ordinary
traces of these components. The measure $\sigma$ has mass one.

For the weighted coefficients, assume `WeightedPadic.HeightSupportStatement`,
regularity of the model, and central equivariance of the weighted
characters in the relative chart for a dual map $d$. In the original
ambient chart the conclusion is

$$
 J_i(x,f\,(b\circ\tilde H_X))=
 b\bigl(e_X^{-1}(p(x))+h_z\bigr)\,J_i(x,f).
$$

This is `WeightedSupport` at the affine projection in `LeviSpectrum`.
The identity uses the supplied imaginary twist law. Realization of the
model by a particular induced family is a separate condition.
