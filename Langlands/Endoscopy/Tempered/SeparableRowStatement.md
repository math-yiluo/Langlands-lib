# Self-dual normalization of separable orbital rows

`Langlands.Endoscopy.Tempered.SeparableRowStatement` gives a measure
normalization for the orbital comparison in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
This derived statement concerns finite rows of integrable orbital terms
with compatible quotient measures over a nonarchimedean local field of
characteristic zero.

Use a finite-dimensional ultrametric space $Y$ with a continuous linear
embedding $\iota$ in a finite-dimensional normed algebra. A group
homomorphism to the multiplicative monoid represents the action by
conjugation at each row representative $X_j$. Assume a local exponential
chart at zero. Write $d_j=d(X_j)$ for the endomorphism represented by
$[\iota X_j,-]$. Let $\beta$ be symmetric and nondegenerate, with each
$d_j$ skew for $\beta$. Fix a unitary additive character $\psi$.

Assume each $\iota X_j$ is annihilated by a separable polynomial over
the base field. Then $d_j$ has nonzero determinant on $Y/\ker d_j$.
There are positive real numbers $a_j$ giving `SelfDualMass` for the
original terms, using the restricted pairing on $\ker d_j$. There is a
second row with the same representatives and self-dual mass one. Its
quotient measures and orbital integrals are multiplied by $a_j$ and its
weights are divided by $a_j$. Consequently the weighted distribution is
unchanged. The two rows satisfy `RegularSlices` for exactly the same
germs, dilation parameters and coefficient functions.

No condition on conjugacy between distinct representatives or on the
invariant fiber is needed for the normalization.
