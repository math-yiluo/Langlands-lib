# Compact orbit comparison for a fixed left coset

This is an internal specialization of `SplitOrbit.comparison` for the
component calculation in the setting of AGIKMS Appendix B, especially
Proposition B.3.2(2a).

For a stable parabolic $P=MU$ of the connected group and a stable inducing
subgroup $Q$, let $w$ represent the orbit of $Qw^{-1}$ under $P$.
`StableCell` requires $P,Q$ closed, the Levi projection $p$ continuous,
$p(P\cap wQw^{-1})\subset M\cap wQw^{-1}$ and
$\theta(w^{-1})=yw^{-1}$ with $y\in Q$. This last condition requires the
left coset itself to be fixed. In particular $y=1$ works for a fixed
representative. The intermediate subgroup used by `diagram` is
$p^{-1}(M\cap wQw^{-1})$. Its inverse image in the Levi is exactly the
Levi stabilizer by `mem_J`.

Write $\sigma$ for the smooth inducing representation of $Q$ and assume
$B\sigma(\theta(q))=\sigma(q)B$. On the orbit stabilizer use the pullback
by $z(x)=w^{-1}xw$. Since $\theta(z(x))=yz(\theta(x))y^{-1}$, the two
stabilizers are preserved. The same calculation with $\theta(x)$ gives
$yz(x)=\theta(z(\theta(x)))y$. Thus $B\sigma(y)$ intertwines the pullback
with its transform by $\theta$. The Levi projection commutes with the
involution by uniqueness of the semidirect decomposition.

Assume the connected group is Hausdorff and compact subsets of $U$ lie in
compact subgroups. `comparison` applies periodic transport with period two to
obtain the compact comparison $E$ on the Levi. If
$f'(x)=B\sigma(y)f(\theta(x))$ on $P$, then
$E([f'])(1)=\mathrm{operator}(E([f])(1))$. Here `operator_mk` identifies
the operator on inducing coinvariants by $[v]\mapsto[B\sigma(y)v]$.
This uses the Haar-corrected coefficient of `ComponentSplit`.
