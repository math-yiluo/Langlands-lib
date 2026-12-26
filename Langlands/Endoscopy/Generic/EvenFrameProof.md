# Extending a hyperbolic frame and correcting the determinant

The theorem `evenFrame` proves `EvenFrameStatement`.

## Coordinate lemmas

The namespace `EvenFrame` provides the standard hyperbolic coordinate vectors
`EvenFrame.left F i` $=e_i$ and `EvenFrame.right F i` $=f_i$, the basis vectors
of `EvenOrthogonal.Space m F` at the coordinates `.inl (some i)` and
`.inr (some i)`. For every vector $x$ and the form $B$ of
`EvenOrthogonal.form m d`,

- `EvenFrame.col_left`: $B(x,e_i)$ is the coordinate of $x$ at `.inr (some i)`;
- `EvenFrame.col_right`: $B(x,f_i)$ is the coordinate of $x$ at `.inl (some i)`;
- `EvenFrame.symm`: $B(x,y)=B(y,x)$.

The first two follow from the definition of `EvenOrthogonal.pairing`, the
third from the conjugate symmetry of the $1$-hermitian form with the identity
involution.

## The proof

Let $A$ be the linear map whose matrix has the column $u_i$ at `.inl (some i)`,
the column $w_i$ at `.inr (some i)` and zero columns at the two coordinates of
the middle plane, so that $Ae_i=u_i$ and $Af_i=w_i$. Let $U$ be the span of
all $e_i$ and $f_i$. The hypotheses on the pairings of the $u_i,w_j$ and the
coordinate lemmas show that $B(Ax,Ay)=B(x,y)$ for $x,y$ among the generators,
hence on all of $U$ by induction on the span in both arguments.

The restriction of $A$ to $U$ is injective. Every element of $U$ vanishes at
the two middle coordinates. If $Ax=Ay$ for $x,y\in U$, then for each $i$ the
coordinate of $x$ at `.inl (some i)` is $B(x,f_i)=B(Ax,Af_i)$, which equals the
corresponding value for $y$; likewise $B(x,e_i)=B(Ax,Ae_i)$ gives the
coordinates at `.inr (some i)`. So $x=y$.

Witt's extension theorem in the form
`EpsilonHermitianForm.exists_isometry_extend_of_injective`, applied with the
nondegeneracy `EvenOrthogonal.form_nondegenerate` (which uses characteristic
zero), gives an isometry $g$ of the whole space that agrees with $A$ on $U$.

By `EvenOrthogonal.det_eq_one_or_neg_one` the determinant of $g$ is $1$ or
$-1$. In the second case replace $g$ by $g\varepsilon$, where
`EvenOrthogonal.epsilon` is the reflection negating the coordinate `.inr none`
of the middle plane. It fixes every $e_i$ and $f_i$, and
`EvenOrthogonal.det_epsilon` shows that it has determinant $-1$, so the product
has determinant $1$ and the same values on the $e_i,f_i$. Its matrix is
invertible, preserves the Gram matrix by
`EvenOrthogonal.MatrixModel.Comparison.gram_preserved`, and has determinant one, so it is an
element of `evenPoints m d`. Its columns at `.inl (some i)` and
`.inr (some i)` are $u_i$ and $w_i$.
