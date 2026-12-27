# Descent of the root coordinates

`SymmetricOrbitCoordinatesStatement` gives the coordinate change needed to
compare quadratic forms on the symmetric orbits in AGIKMS, Appendix D, proof
of Lemma D.3.1, p. 187. The statement works algebraically over a characteristic-zero
field $F$ with algebraic closure $K$.

Let $R_i$ be a finite family of Galois root sets, each a single orbit of
$\alpha_i$ and stable under negation. A nonzero $a_i$ is fixed by automorphisms
fixing $\alpha_i$ and negated by those carrying $\alpha_i$ to $-\alpha_i$.
Let $E_i$ be the finite fixed field of the unordered pair stabilizer and write
$d_i=a_i^2\in E_i^\times$. Take Galois-equivariant $K$-valued $F$-linear root
coordinates $P_\beta$ separating the vectors of an $F$-space $V$ of dimension
$\sum_i |R_i|$.

There is an $F$-linear isomorphism $V\simeq\prod_i E_i^2$ giving coordinates
$(x_i,y_i)$ in which $P_{\pm\alpha_i}(v)=x_i\pm a_i y_i$. If a coefficient
function $c$ takes the value $\sigma u$ on both signs of $\sigma\alpha_i$
for each $\sigma$ and some $u\in E_i$, then in $K$

$$
\sum_{\beta\in R_i} c(\beta)P_\beta(v)P_{-\beta}(v)
=2\operatorname{Tr}_{E_i/F}\bigl(u(x_i^2-d_i y_i^2)\bigr).
$$

This applies with different coefficients to the same coordinates. Obtaining
separating, equivariant projections from Lie root spaces is a further step.
