# Volume factors for two orbital variables

`OrbitStagesStatement` gives the quotient changes used in the geometric expansion in J. Arthur, *A local trace formula* (1991), p. 21, (3.5), and J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.1, p. 61 and V.3, p. 63. The statement isolates measure theory and applies also to closed subgroups of a second countable locally compact Hausdorff group $\Gamma$.

Let $A\le T\le\Gamma$ be closed. Use compatible quotient measures on $A\backslash\Gamma,T\backslash\Gamma,A\backslash T$, using the same Haar measures on each occurrence of the groups. For a real continuous compactly supported function $b$ write

$$W_H(Hx,Hy)=\int_H b(x^{-1}ty)\,dt$$

as in [UnfoldedWeyl](UnfoldedWeyl.md). If $A$ is central in $\Gamma$ and $b$ averages over $A$ to $1_U$, then

$$W_T(Tx,Ty)=\int_{A\backslash T}1_U(Ax^{-1}ty)\,d\dot t.$$

This integral is absolutely convergent even without compactness of $A\backslash T$. For $A=A_G$ and $T=A_M$ it is the relative truncation integral in Arthur's formula.

Now suppose $A\backslash T$ is compact of mass $c$. Centrality and the cutoff condition are unnecessary for the two change of measure identities. Write $\pi:A\backslash\Gamma\to T\backslash\Gamma$ for projection and $F^*=F\circ(\pi\times\pi)$. For every integrable complex function $F$ on $(T\backslash\Gamma)^2$,

$$\int_{(A\backslash\Gamma)^2} F^*=c^2\int_{(T\backslash\Gamma)^2} F.$$

For every continuous compactly supported $F$ on the same space and every $b$ as above,

$$\int_{(A\backslash\Gamma)^2} F^* W_A=c\int_{(T\backslash\Gamma)^2} F W_T.$$

The statement includes absolute convergence. Here one can take $A=A_M$ and $T=G_X$ for an elliptic regular element of a Levi with compact intermediate quotient. The first formula allows weights already defined on the centralizer quotient to be included in $F$. In the second formula the subgroup used for averaging changes, which absorbs one factor of $c$.
