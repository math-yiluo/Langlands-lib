# Induction with a retained general linear coordinate

`StarMiddleInductionStatement` constructs the functor used in the middle term of the cuspidal calculation for AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem C.1.1, pp. 166–167. It treats the contribution where the first general linear input in the outer product is the unit. This term retains the general linear coordinate of the lower Jacquet factor and induces on the residual group.

Write $G=\mathrm{GL}_n(E)$. The upper Levi $L$ has coordinates $G\times H'$, and the lower parabolic $P$ in $H'$ has Levi with coordinates $G\times M$. Given a smooth representation $A$ of the lower Levi and a fixed smooth $Y$ of $G$, `TableLevi.middleFunctor` induces from $G\times P$ to $G\times H'$ and pulls back to $L$. Its inducing action at $(z,p)$ is
$$
\delta_P(p)^{1/2} Y(y)\otimes A(z,m),
$$
where $(y,m)$ is the Levi projection of $p$ and the coordinates in $A$ use the inverse Levi identification. The carrier universe includes the universes of both groups.

Over a nonarchimedean local field, suppose $P$ is closed, the Levi projection is continuous and $P\backslash H'$ is compact. The functor preserves zero morphisms and short exact sequences. For every smooth $Z$ and every residual irreducible label $q$ its value on $Z\boxtimes q$ is equivalent to $Z\boxtimes\operatorname{Ind}_P^{H'}(Y\boxtimes q)$ with normalized induction. The statement leaves the identification of this construction with a particular geometric grade separate.
