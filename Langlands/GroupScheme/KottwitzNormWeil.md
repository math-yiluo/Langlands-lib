# Transferred binary norm forms and the Weil index

`NormStabilization.weilIndex_eq` compares functions $f,g:X\to K$ related
by `NormStabilization k f g`. For a nontrivial unitary additive character
$\psi$ such that $\psi\circ f$ and $\psi\circ g$ are characters of second
degree, it gives

$$
\gamma(\psi\circ f)=(-1)^k\gamma(\psi\circ g).
$$

The zero-step case is invariance under the given additive homeomorphism.
In a step with additive surjection $\ell:E\to K$, pull $\psi$ back to
$\chi=\psi\circ\ell$. Continuity and surjectivity make $\chi$ a continuous
nontrivial character. For $N(x,y)=x^2-dy^2$ the index of $\chi(tN)$ is
the product of the two one-dimensional indices with coefficients $t,-dt$.
The corresponding two functions are characters of second degree, so the
product and its product with the original character are also of second
degree.

`Theta.weilIndexOne_mul_four` gives the Hilbert symbol $(d,t)_E$ as the
product for $1,-d,-t,dt$. Negating a coefficient inverts its index.
Consequently the ratio of the indices of $\chi(N)$ and $\chi(tN)$ is
$(d,t)_E$, which equals $-1$ by the assumed failure of the norm equation.
The inductive comparison of the two enlarged functions now gives the result
by multiplicativity and cancellation of a nonzero Weil index. This works
with a different field and surjection in each step.
