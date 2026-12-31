# Normalizing the matrix orbital distribution

`Langlands.Endoscopy.Tempered.MatrixOrbitNormalizationStatement` gives
an existence result for the measure convention in the regular slice
calculation of `MatrixKernelSlicesStatement`. This is an auxiliary step
for the comparison of regular nilpotent coefficients in AGIKMS,
Appendix D.4, p. 189.

Let $Z$ be a matrix subspace over a characteristic zero nonarchimedean
local field $F$, with entries in a finite normed extension $E$. Let
$H$ be a matrix group acting on $Z$, by conjugation at $x$, with an
exponential chart $e$ around zero. Use a nondegenerate pairing
$\beta(y,z)=t(\operatorname{tr}(yz))$ for an $F$-linear $t:E\to F$.
Write $d$ for the commutator with $x$. Assume that the injective linear
frame $C$ parametrizes the centralizer of $x$ in $Z$, and give its
parameter space a Haar measure $db$.

Given any convergent compatible quotient orbital distribution $D$ at
$x$, there is a positive real multiple of $D$ realized by a compatible
quotient orbital term $N$ at the same point with weight one. There is
a compact open additive subgroup $M$ whose annihilator for
$\psi(\beta(z,dy))$ is $M+\ker d$. In the chart $e\circ C$ the
stabilizer measure compatible with the new quotient measure has mass
coefficient

$$
q=\frac{dy(M)}{db(C^{-1}M)}\ne 0,
$$

where $dy$ is the self-dual measure for $\psi\beta$. This is the
`FrameMass` condition. The result works for any such orbit and uses
convergence of the original orbital distribution as a hypothesis.
