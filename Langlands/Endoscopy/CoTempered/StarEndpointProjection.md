# Projecting inducing data to a single endpoint

In the repeated-block argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.5 and Appendix C, Remark C.1.2 and Theorem C.4.4, a constituent of an induction can be tested at the positive endpoint. `StarEndpointProjectionStatement` gives a sufficient criterion using only a coefficient on the original inducing space and the usual conditions for a Jacquet module.

Let $A$ be a parabolic model for the ambient group with simple inducing representation $\theta$. Let $L$ be a table Levi with linear factor $\mathrm{GL}_n(E)$, $E$ a local field, and let $\rho$ be a smooth admissible irreducible representation of that factor. Write $\alpha$ for $\theta$ inflated and twisted by the half character of $A$, and $j(z)$ for the Levi element corresponding to $(z,1)$ in $L$. `TableLevi.EndpointProjection` requires that the unipotent subgroup $U$ of $L$ and all $j(z)$ belong to the parabolic of $A$. It requires a nonzero linear map $p$ from the space of $\theta$ to the space of $\rho$ satisfying

$$p\alpha(w)=p\quad(w\in U),\qquad
\delta_L^{-1/2}(j(z))p\alpha(j(z))=\rho(z)p.$$

Here the inverse half character is computed from the action on $U$. Assume the modulus is trivial on $U$, and the normalized Jacquet module of a smooth representation $\pi$ along $L$ is admissible of finite length. Given such a projection, any nonzero intertwiner of $\pi$ into the induction of $\theta$ along $A$ implies the existence of a nonzero intertwiner of $\pi$ into normalized induction along $L$ with inducing factors $\rho$ and some smooth admissible irreducible residual representation. The projection is independent of the choice of summand in the first induction.
