# Centralizer masses in self-dual coordinates

This is a derived normalization for the comparison of regular orbital
integrals in [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3),
pp. 188–189. It makes the measure convention independent of the auxiliary
coordinates used for the regular slices.

For an orbit term $T$, let $d$ be the commutator by $T.x$ on $Y$, and put
$K=\ker d$. `OrbitTerm.SelfDualMass` says that a stabilizer Haar measure
compatible with the ambient and quotient measures gives mass $a$ times
self-dual volume to the exponential images of sufficiently small compact
open subsets of $K$. The self-dual measure uses $\psi$ and $\beta|_K$.
This definition uses the inclusion of $K$ as the frame in `OrbitTerm.FrameMass`.

`Langlands.Endoscopy.Tempered.SelfDualFrameStatement` assumes an ultrametric
Lie space over a characteristic-zero nonarchimedean local field, a linear
embedding into a finite-dimensional normed algebra, a conjugation formula
at $T.x$, and a chart realized by the exponential. The symmetric form
$\beta$ is nondegenerate, $d$ is skew adjoint for it, and the determinant
induced on $Y/K$ is nonzero. Then a positive real mass exists. For every
linear identification $C:B\to K$ the mass condition at any coefficient is
equivalent to the frame condition in $B$ with the self-dual measure for
$\beta(C\cdot,C\cdot)$ and $\psi$. The quotient measure remains fixed.
