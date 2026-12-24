# Arthur's face terms on the real centralizer quotient

`RealJData.arthurFaceIntegral` is the term on the ambient group for a face
$Q$ in the proof of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue I*, II.1.5, pp. 194–195, before descent to the Levi and
application of the constant term. Write $a=\exp H$ in the perturbing torus.
The term is
$$
D^{\widetilde G}(a\gamma)^{1/2}
\int_{M_\gamma(\mathbb R)\backslash G(\mathbb R)}
  \omega(g) f(g^{-1}a\gamma g) (r^{\rm Art}v)_M^Q(\gamma,a,g)\,dg.
$$
The point $\gamma$ is represented by `p`. The denominator uses the real
points of the neutral algebraic centralizer in the initial Levi, transported
into the ambient group. The measure is the Weil quotient of the specified
Haar measures. `weightedOrbit` implements the character factor and gives
zero when the character is nontrivial on the denominator.

`arthurFaceWeight` expands the last factor as a sum over Levi spaces of
the Levi root set of $Q$. For each such space it multiplies the original
correction by the spectral value of the induced height family, formed
from the chambers $Q\cup S$. The heights are those on the ambient group.
Left multiplication by a Levi element shifts each initial height by the
same projected logarithm. On every induced family this multiplies the
spectral sum by one common exponential with limit one. The existence of
the original spectral limit follows from positivity of the negative heights
and preservation of the family property by restriction and induction.
Thus the weight is invariant under the initial Levi and descends to the
quotient. Absolute integrability and the perturbation limit are separate
analytic questions.
