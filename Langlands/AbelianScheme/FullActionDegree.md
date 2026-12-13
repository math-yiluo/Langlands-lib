# Degrees of a full integral action

These are consequences of the determinant description of the Euler degree and the Weil bound for the Frobenius minimal polynomial. Let an abelian scheme of dimension $g$ over a field carry an action of the integers of a number field $L$ of degree $2g$.

## Degree of an integer

Choose a prime $\ell$ invertible in the base field. The geometric rational Tate module has dimension $2g$, hence is nonzero. Its action shows the rational endomorphism algebra is nontrivial. By localization the given action extends to a rational algebra homomorphism from $L$, necessarily injective. After extending scalars to $\mathbf Q_\ell$ it remains injective by flatness. Composing with the Tate action preserves injectivity by the theorem for rationalized Hom groups, applied to endomorphisms.

A primitive element generates $L$ as an algebra. Thus `Langlands.exists_conj_of_adjoin_eq_top` applies to this representation and the regular representation after scalar extension, since both have dimension $[L:\mathbf Q]$. Taking determinants and using compatibility with base change gives the field norm. For integral elements this equals the integral norm, and the Tate determinant formula identifies it with the Euler degree. A nonzero element has nonzero norm, so its action must be an isogeny. Its degree at every point therefore equals the absolute norm of its principal ideal (`full_action_degree`).

## Frobenius

Suppose the ground field has $q$ elements and $\pi$ acts by field Frobenius. The embeddings of $L$ and the Frobenius algebra into rational endomorphisms identify the minimal polynomial of $\pi$ with the Frobenius minimal polynomial. Every complex embedding sends $\pi$ to a root of that polynomial, of absolute value $\sqrt q$ by the Weil number theorem. The product over the $2g$ embeddings gives $q^g$ for the absolute ideal norm (`frobenius_norm`).
