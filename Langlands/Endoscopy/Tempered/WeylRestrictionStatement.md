# Restricting a normalized Weyl operator along a coset

`Langlands.Endoscopy.Tempered.WeylRestrictionStatement` is an internal comparison for the connected restriction in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Remark D.2.2, p. 182. It uses the integral and the normalization of §1.7, pp. 24–25, and the pointwise action after normalization in §1.10, p. 30.

For a parabolic model $P$ with unipotent radical $N$, write $w$ also for the chosen representative. `WeylLine` concerns a family of inducing representations $\pi_z$ on a common space and operators $R_z$ to the corresponding Weyl translates. Near a convergence point $s$, away from $s$ itself, it requires

$$
r(z)(R_z f)(x)=
\int_{(w N w^{-1}\cap N)\backslash N} f(w^{-1} n x)\,dn
$$

in `HasWeylIntegral`, tested against smooth dual vectors. Smooth dual vectors at zero must remain smooth near $s$ in that punctured neighborhood. On flat sections, evaluations of the normalized operators against those vectors must be meromorphic on the specified set $S$ and continuous at zero. This formulation allows $r$ to have a zero or pole at zero.

Compare two such lines for $P$ in $G$ and $Q$ in $H$. A homomorphism $\iota:H\to G$ carries the representative $u$ to $w$ and identifies the radicals by the given isomorphism. The induced identification of integration quotients must carry the measure for $Q$ to that for $P$. The two scalar normalizations are the same function, nonzero on a punctured neighborhood of $s$, and $S$ is preconnected and contains both $s$ and zero.

Suppose $p$ is a linear map of inducing spaces pulling smooth dual vectors back to smooth dual vectors at zero. The hypothesis on two flat sections near $s$ is

$$p(f_z(\iota(y)x))=a_z(y b)\qquad(y\in H).$$

The conclusion is $p((R_0 f_0)(x))=(T_0 a_0)(b)$ for the two normalized operators. The integral comparison is scalar after pairing with a smooth dual vector. Equality continues as an equality of meromorphic germs, then regularity at zero and separation by the smooth dual give the vector equality. For separation the smaller inducing representation at zero is smooth and its group has cofinal compact open subgroups.

If the paired Levi maps satisfy $p'A=Bp$, the resulting equality for `Lift.selfMap` uses $p'$ on the output. This separates comparison of the Levi actions from comparison of the normalized integrals. Taking $\iota$ to be the identity component inclusion and $a_z=0$ tests vanishing along an exterior coset. On the identity component $p$ can instead be a projection to an inducing summand. The hypotheses still require the respective flat sections, quotient measures and analytic properties in either use.
