# Support of a toral sum in a geometric Lie filtration

The geometric input to Waldspurger, *Endoscopie et changement de caractéristique* (preprint), §5.3, p. 51, (2), is a restriction on positions at which a good element plus its deeper remainder has the required depth. `LeadingAbsoluteStatement` formulates the split calculation underlying this restriction, using the Lie filtration over the separable closure $\Omega$.

Let $C$ be a chart with root vectors produced from its pinning by Weyl words. Suppose the Weyl order is invertible in the residue field. For a `LeadingPair` write $z,x$ for the toral Lie elements in $C$ with coordinates $Z_0$ and $Z_0+X_0$. Let $d$ be the leading depth. For $v$ in the rational apartment, `Chart.splitStabilizer` is the subgroup $K_v$ of $G(\Omega)$ preserving every depth bound given by `Chart.splitBound` at $v$. The adjoint action ignores translations in the center. Closure under products and inverses follows by composing the equivalences of bounds and applying them to inverse translates.

The statement asserts that

$$
 \operatorname{Ad}(g^{-1})x\in\mathfrak g_{v,d}
 \quad\Longrightarrow\quad g\in G_z(\Omega)K_v.
$$

This formulation uses the fact that the full chart torus centralizes $z$. Over $\Omega$ the values of the torus characters allow arbitrary rational translations of the apartment. Thus the choice of a second apartment position in the centralizer can be absorbed into the centralizer factor. The assertion only concerns the geometric group and leaves rational conjugacy and central heights separate.

One way to see the origin of the factorization is to translate $v$ to zero, divide the Lie elements by a scalar of valuation $d$, and take a split Iwasawa decomposition with the roots vanishing on $Z_0$ in the Levi. Write $g=luk$ with $l$ in this Levi and $u$ in the unipotent radical. Projection to the Levi first forces $Y=\operatorname{Ad}(l^{-1})x$ to be integral in the scaled coordinates. In the successive positive cocharacter degrees the linear term of conjugation by $u^{-1}$ is given up to sign by $\operatorname{ad}Y$. Each block is integral and its determinant is a unit by conjugacy to the toral block, since the scaled sum has unit evaluations on all roots of the radical. Solving in increasing degree therefore forces the unipotent coordinates to be integral, giving the required factorization.
