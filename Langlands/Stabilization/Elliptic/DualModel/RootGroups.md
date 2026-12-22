# Root groups of the dual group in induced matrix coordinates

- `eq_zero_of_forall_dualTorus`: complex points of the dual torus
  $\operatorname{Hom}(Y,\mathbb C^\times)$ separate the elements of the free lattice $Y$. For
  $v\neq 0$ with nonzero coordinate $c$ in a basis, the character sending the basis vector to
  $2$ and the others to $1$ takes the value $2^c\neq 1$ at $v$.
- `rootPoint_injective`: $r\mapsto x_j(r)$ is injective, because its Chevalley matrix
  `(cdata D).x j r` is (`ChevalleyData.x_injective`).
- `rep_rootPoint_polynomial`: the entries of `rep D φ (x_j(r))` are polynomials in $r$. The
  composite of the induced representation with the root group $\mathbf G_a\to\widehat G$ is a
  matrix representation of the additive group, whose matrices are given by a polynomial matrix
  (`MatrixRepresentation.VectorGroupPolynomial.polynomialMatrix_aeval`).
- `exists_rootCurve`: for every index $j$, the curve $u(r)=\rho(x_j(r))$ is injective,
  additive, has values in the image of $\rho$ and polynomial entries, and satisfies
  $$\rho(\kappa)\,u(r)\,\rho(\kappa)^{-1}=u\bigl(\kappa(\alpha_j^\vee)\,r\bigr)$$
  for all points $\kappa$ of the dual torus (`dualSection_conj_rootPoint`). So each coroot of
  `D` is the weight of such a curve.
