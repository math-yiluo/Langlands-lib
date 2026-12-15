# Differentiating the complex adjoint graph

`adjointPolynomialGraph` uses two blocks of equations. First, `polynomialLieTangent` supplies finitely many real polynomial functions vanishing on the group matrices and testing the tangent space. Enumerating this finite set gives a polynomial map whose derivative kernel at $g$ consists of variations $gX$ with $X$ in the real Lie algebra.

The second block comes from `quadraticTangent` on the graph of the complex adjoint action. Write $j$ for the inclusion of the real algebra into its complexification and $i$ for the inclusion of the complex Lie algebra there. For each fixed $Y$, the intertwining identity in `InnerTypeConnectedProof` gives

$$
i(aY)j(g)=j(g)i(Y),\qquad a=\operatorname{Ad}(g).
$$

This is quadratic in the pair. For a variation $(gX,C)$ in the common kernel, `QuadraticTangent.vector` therefore gives

$$
i(CY)j(g)+i(aY)j(g)j(X)=j(g)j(X)i(Y).
$$

Using the intertwining identity once more, the right side after subtracting the second term becomes $j(g)i([1\otimes X,Y])$. By intertwining, cancellation of the unit $j(g)$ and injectivity of $i$, one gets $CY=a[1\otimes X,Y]$. The product and composition rules for derivatives then combine the two blocks into the asserted polynomial map.
