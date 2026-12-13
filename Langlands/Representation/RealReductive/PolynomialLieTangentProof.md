# Differentials of the vanishing ideal of a real reductive group

Write $\rho$ for the matrix realization. The proof of `polynomialLieTangent`
uses the ideal $I$ of all real polynomial functions vanishing on $\rho(G)$.
Expanding each linear functional in a finite dual basis shows that the
polynomial function algebra is finitely generated over $\mathbb R$. It is
therefore Noetherian. Choose a finite generating set $S$ of $I$.

Suppose $v$ annihilates the differentials of $S$ at $\rho(g)$. Induction on
ideal membership extends this to all of $I$ by the product rule, since the
factor in $I$ vanishes at $\rho(g)$. Put $X=\rho(g)^{-1}v$. For any $h\in G$
and $p\in I$, the polynomial $y\mapsto p(\rho(hg^{-1})y)$ belongs to $I$.
Differentiating at $\rho(g)$ shows that
$$
 D_X p(y) = dp_y(yX)
$$
vanishes at $y=\rho(h)$. Induction on polynomial expressions shows both
that left translation preserves polynomiality and that $D_X p$ is a
polynomial. Thus $D_X$ preserves $I$.

For $p\in I$, differentiating $p(\exp(tX))$ replaces $p$ by $D_Xp$.
Induction now gives vanishing of every derivative at zero. The curve is
real analytic on $\mathbb R$, so infinite order at zero implies identical
vanishing. In particular this applies to the equations for the algebraic
hull. The exponential curve lies in the hull, hence in its open subgroup
$\rho(G)$ by connectedness, using the exponential criterion from
`SplitComponentIntegralWeights`. This gives $X\in\operatorname{Lie}(R)$.

Conversely, when $X$ belongs to the Lie algebra, $\rho(g)\exp(tX)$ lies
in the group image. Composing with any $p\in I$ and differentiating at
zero gives $dp_{\rho(g)}(\rho(g)X)=0$, as required.
