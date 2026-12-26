# Proof of the orbit polynomial from an invariant pairing

`Langlands.Endoscopy.Weighted.Unramified.raoForms` proves
[`RaoFormsStatement`](RaoForms.md), the linear algebra criterion derived from
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5. The proof follows the route sketched on the statement page. It works
in the quotient $\bar U=U/(U\cap\mathfrak p)$, which in Lean is the quotient
of `U` by `𝔭.comap U.subtype`. The auxiliary lemmas live in the namespace
`Langlands.Endoscopy.Weighted.Unramified.RaoForms`.

## The form on the quotient

Invariance of $\beta$ and the antisymmetry of the bracket give
$\beta([y,a],b)=\beta(y,[a,b])$ (`bracket_swap`). Let $y\in U^\perp$ and
$a,b\in U$ with $a\in\mathfrak p$ or $b\in\mathfrak p$. Then $[a,b]\in U$
because $[\mathfrak p,U]\subseteq U$. By symmetry of $\beta$ the value
$\beta([y,a],b)$ vanishes (`form_vanish`). Hence the form
$B_y(a,b)=\beta([y,a],b)$ on $U$ (`adForm`) descends through
`LinearMap.liftQ₂` to a bilinear form on $\bar U$ (`exists_quotForm`).

Fix the basis `qbasis` of $\bar U$ given by `Module.finBasis`. Indexed by
`Fin (qdim U 𝔭)`, it has $\dim\bar U$ vectors. The function `qlift` chooses
representatives $\tilde e_j\in U$ of its vectors. The matrix
`formMatrix β U 𝔭 y` has entries $\beta([y,\tilde e_j],\tilde e_k)$.
By `formMatrix_eq` it is the matrix of the descended form in `qbasis`.

**Radical criterion** (`det_formMatrix_ne_zero_iff`). For $y\in U^\perp$,
$$
 \det\operatorname{formMatrix}(y)\ne0\iff
 \bigl(a\in U,\ [y,a]\in U^\perp\implies a\in\mathfrak p\bigr).
$$
The determinant is nonzero exactly when the descended form is nondegenerate
(`LinearMap.BilinForm.nondegenerate_iff_det_ne_zero`). By
`LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft` this holds when the
left radical is zero. By symmetry, $a\in U$ lies in the left radical before
the quotient exactly when $\beta(b,[y,a])=0$ for all $b\in U$, that is, when
$[y,a]\in U^\perp$.

## The polynomial

A linear form $L$ on $F^\alpha$ gives the polynomial
$\sum_a L(e_a)X_a$ (`linPoly`), whose value at $x$ is $L(x)$
(`eval_linPoly`). The entries $x\mapsto\beta([i(x),\tilde e_j],\tilde e_k)$
are linear forms (`entryMap`). The polynomial $P$ (`orbitPoly`) is the
determinant of the matrix of their linear polynomials. Evaluation is a ring
homomorphism, so it commutes with the determinant (`RingHom.map_det`). Hence
$P(x)=\det\operatorname{formMatrix}(i(x))$ (`eval_orbitPoly`). Every $i(x)$
lies in $V=U^\perp$.

- *Nonvanishing at $x_0$.* By the radical criterion it suffices to show
  that $a\in U$ with $[i(x_0),a]\in U^\perp$ lies in $\mathfrak p$. As
  $\beta$ is nondegenerate and reflexive,
  $\mathfrak p=(\mathfrak p^\perp)^\perp$
  (`LinearMap.BilinForm.orthogonal_orthogonal`). Every element of
  $\mathfrak p^\perp=[i(x_0),U]$ has the form $[i(x_0),u]$ with $u\in U$.
  For such an element, invariance gives
  $\beta([i(x_0),u],a)=-\beta(u,[i(x_0),a])=0$.
- *Empty index type.* Then $x_0=0$, so $i(x_0)=0$ and
  $\mathfrak p^\perp=[0,U]=0$. The same double orthogonal argument gives
  $U\subseteq\mathfrak p$. Then $U\cap\mathfrak p$ is all of $U$, the
  quotient $\bar U$ is zero and $P$ is the determinant of an empty matrix,
  which is $1$.
- *The equivalence for every $x$.* This is the radical criterion at
  $y=i(x)$, rewritten with $V=U^\perp$.

## The linear action

`RaoLinearAction` is witnessed by the index type `Fin (qdim U 𝔭)` and the
matrices $x\mapsto\operatorname{formMatrix}(i(x))$. Their determinants are
$P(x)$ by `eval_orbitPoly`. Fix $q\in Q$ and take $A$, $S$, $T$ from the
hypothesis. From $A(U)=U$ and $S(a)=A(a)$ for $a\in\mathfrak p$, the map
$A$ preserves $U$ and $\mathfrak p$. Thus it induces an endomorphism
`quotMap` of $\bar U$. Let $W$ be its matrix in `qbasis`. The proof uses
the same $T$.

**Transformation law** (`formMatrix_transform`). For $y$ and $A(y)$ in
$U^\perp$,
$$
 W^{\mathsf T}\,\operatorname{formMatrix}(A(y))\,W=\operatorname{formMatrix}(y).
$$
By `LinearMap.BilinForm.toMatrix_comp`, the left side is the matrix of the
form $(\bar a,\bar b)\mapsto B_{A(y)}(A a,A b)$. Since $A$ preserves the
bracket and $\beta$,
$$
 \beta([A y,A a],A b)=\beta(A[y,a],A b)=\beta([y,a],b).
$$
The proof applies this with $y=i(x)$ and $A(i(x))=i(T x)$.

**Determinant identity** (`abv_det_identity`). For any absolute value on
$F$,
$$
 |\det S|\cdot|\det(A\text{ on }\bar U)|=|\det T|.
$$
Mathlib's `LinearMap.det_eq_det_mul_det` splits $\det(A|_U)$ in two ways.
The first uses the invariant subspace $U\cap\mathfrak p$, the second
$U\cap U^\perp$. The restriction of $A$ to $U\cap\mathfrak p$ is conjugate
to $S$. Its restriction to $U\cap U^\perp$ is conjugate to $T$ through
$i:F^\alpha\cong V=U^\perp\subseteq U$. Conjugate maps have the same
determinant (`det_eq_of_intertwine`, from `LinearMap.det_conj`). The
remaining factor is the determinant of the map that $A$ induces on
$U/(U\cap U^\perp)$. By `abv_det_quotMap_orthogonal` it has absolute value
one. Indeed, the restriction of $\beta$ to $U$ descends to a form on this
quotient, and this form is nondegenerate by symmetry. The induced map
preserves the form. An isometry of a nondegenerate form has squared
determinant $1$ (`det_sq_of_isometry`, by `toMatrix_comp`).

Finally `LinearMap.det_toMatrix` identifies $\det W$ with the determinant of
`quotMap`. Use the identity with the residue normalized absolute value. The
hypothesis $\Delta_Q(q)=|\det S|^{-1}$ and $|\det S|\ne0$ then give
$|\det W|=\Delta_Q(q)\,|\det T|$.
