# The central epsilon factor of a quadratic character

`Langlands.LocalFactor.PadicAbelian.QuadraticEpsilonStatement` gives the
quadratic epsilon identity of AGIKMS, *Local intertwining relations and
co-tempered A-packets*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5, p. 190. It is formulated for finite extensions $F$ of
$\mathbf Q_p$ with carrier in `Type`, using the supplied local field topology.
There is no restriction on the prime $p$.

Fix a nontrivial continuous unitary additive character $\psi$ of $F$ and a
self-dual additive Haar measure $\mu$ for $\psi$. For $a\in F^\times$ let
$\chi$ be a continuous quasicharacter of $F^\times$ with complex values
$\chi(x)=(a,x)_F$. Then
$$
 \epsilon(1/2,\chi,\psi,\mu) = \gamma(\psi)/\gamma(a\psi).
$$
The character condition specifies the Hilbert-symbol character pointwise
and permits the trivial character when $a$ is square. On the left,
`langlandsEpsilonAtSelfDual` uses Tate's conductor formulas with $\mu$.
On the right, $\gamma(b\psi)$ is the one-dimensional Weil index of
$x\mapsto\psi(bx^2)$ defined by the Gaussian integral. This is the factor
used for the quadratic summands of the character lattice in D.5.
