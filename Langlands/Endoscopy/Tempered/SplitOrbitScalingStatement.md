# Square homogeneity for the split regular orbit

`adjointAction` acts on the trace model `lieSpace` by $X\mapsto gXg^{-1}$.
Let $G$ be the split symplectic or split odd special orthogonal group of rank
$n$ over a nonarchimedean local field $F$ of characteristic zero. Let
$Y$ be a sum of the negative simple vectors with all coefficients nonzero,
and $H$ its stabilizer. Equip the Lie algebra with its finite-dimensional
module topology. Use Borel measurable structures, bi-invariant Haar measures
on $G$ and $H$ and a compatible measure $\nu$ on $H\backslash G$ in the
sense of `QuotientIntegration.IsCompatible`.

`SplitOrbitScalingStatement` concerns a distribution $D$ on the Lie algebra
which on each Schwartz–Bruhat test $\phi$ equals the orbital integral
$\int_{H\backslash G}\phi(g^{-1}Yg)\,d\nu$. For every $t\in F^\times$ it asserts
$$
 D\bigl(X\mapsto\phi(t^{-2} X)\bigr)= |t|_F^{2n^2} D(\phi),
$$
where the absolute value is the modulus of additive Haar measure. This is
`Tempered.SquareHomogeneous` for the regular orbit. The statement assumes
the distribution and the stated measures. It does not establish convergence
or construct a normalization of orbital integrals.

This derived scaling calculation concerns the regular nilpotent terms of the
local expansion used in [Atobe et al., Appendix D.5](https://arxiv.org/abs/2410.13504v3),
pp. 189–191.
