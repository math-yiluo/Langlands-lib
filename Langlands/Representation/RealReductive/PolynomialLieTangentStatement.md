# Polynomial equations detecting the translated Lie algebra

Let $R$ be a real reductive group with realization $\rho:G\to A^\times$ in
a finite dimensional real algebra. `PolynomialLieTangentStatement` asserts
that there is a finite family $S$ of real polynomial functions on $A$,
all vanishing on $\rho(G)$, such that for every $g\in G$ and $v\in A$,
$$
 \bigl(\forall p\in S,\; dp_{\rho(g)}(v)=0\bigr)
 \quad\Longleftrightarrow\quad \rho(g)^{-1}v\in\operatorname{Lie}(R).
$$

The motivation is to impose group membership in a polynomial system whose
linearization must detect tangent directions. One can use generators of
the entire vanishing ideal. The original equations defining the algebraic
hull need not themselves detect all transverse directions at first order.
