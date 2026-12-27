# Jacquet restriction in the residual coordinate

`StarMiddleJacquetStatement` isolates the tensor calculation for the middle term at the inducing rank in the setting of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem C.1.1, pp. 166–167. It is an auxiliary fact about normalized Jacquet modules.

Take successive table Levis $L$ and $P$ of the same general linear rank $n$. Use $L$ to write its Levi group as $\mathrm{GL}_n(E)\times H'$. Assume that group is locally compact. Suppose a closed subgroup $N$ is identified topologically by $e$ with the radical $U_P$ in the second coordinate, so that $x\in N$ has coordinates $(1,e(x))$. Let $A$ normalize $N$, and let $f:A\to M_P$ be a homomorphism giving the second coordinate on $A$. Then `L.residualCoordinates f` records the first coordinate and $f$ together.

For smooth representations $Y$ of $\mathrm{GL}_n(E)$ and $Q$ of $H'$, the normalized $N$-Jacquet representation of $Y\boxtimes Q$ on $A$ is equivalent to the pullback of $Y\boxtimes r_P(Q)$ by these coordinates. Here $r_P$ also includes the inverse half-modulus. The statement asserts existence of an equivariant linear equivalence and requires no irreducibility or finite length.
