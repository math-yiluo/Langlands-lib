# Twisted duality on a classical Levi subgroup

`MixedLeviDualStatement` is a derived step in the MVW argument of [AGIKMS, Theorem C.4.4(2), pp. 175–176, used in §7.6, p. 132](https://arxiv.org/abs/2410.13504v3). It isolates the passage from duality on two inducing factors to duality on the actual normalized induction.

Let $L$ be a table Levi in an ambient group $H$, with parabolic $P$, radical $U$ and Levi quotient identified with $\mathrm{GL}_n(E)\times G$. The field data are nonarchimedean. `Geometry` requires $H$ unimodular, $P$ closed with compact left quotient, the Levi projection continuous, and the modular character of $P$ equal to the Haar modulus of its conjugation on $U$. The topological automorphism $\theta$ of $H$ preserves $P$ and $U$. After projection it acts by $\alpha$ and $\beta$ on the two factors.

Write $D_\gamma$ for pullback of the smooth contragredient by $\gamma$. For smooth general linear representations $Y,X$ with $Y$ admissible and an admissible irreducible label $\tau$ of $G$, assume `LinearExchange`, namely $D_\alpha Y\simeq X$, and $D_\beta\tau\simeq\tau$ on the chosen model. Then

$$D_\theta i_P^H(Y\boxtimes\tau)\simeq i_P^H(X\boxtimes\tau).$$

Both inductions are `TableLevi.induceTensor` along the same $L$. In the application $Y$ and $X$ correspond to the negative and positive segments. Their linear exchange and the residual irreducible duality remain hypotheses, as does the existence of the automorphisms. The theorem does not require a choice of quotient of either induction.
