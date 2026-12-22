# Polynomial equations in entries and inverse entries

`Endoscopy.Generic.IsPolynomiallyDefined H` says that a subgroup
$H\subseteq\mathrm{GL}_n(\mathbb C)$ is the common zero set of polynomials in the entries
$x_{ij}$ and the inverse entries $(x^{-1})_{ij}$. The algebraicity condition of
`MatrixLGroup.Algebraic` uses polynomials in the entries alone. This module passes from the
first kind of equation to the second.

The coordinate ring with inverse entries maps to the localization
$\mathbb C[x_{ij}][\det^{-1}]$ (`coordinateLocalization`). The inverse entry
$(x^{-1})_{ij}$ goes to $\operatorname{adj}(x)_{ij}\cdot\det^{-1}$. Evaluation at an
invertible matrix $y$ factors through the localization (`evalLocalization`,
`evalLocalization_coordinateLocalization`).

`mem_of_forall_entryPolynomial`: let $H$ be polynomially defined and let $x$ satisfy every
entry polynomial vanishing on $H$. Each defining equation $s$ of $H$ becomes $r/\det^k$ in
the localization with $r$ a polynomial in the entries, so
$s(y)\det(y)^k=r(y)$ for all invertible $y$. The polynomial $r$ vanishes on $H$, hence at
$x$. Since $\det(x)\neq 0$, also $s(x)=0$, and $x\in H$.
