# The fixed centre of the even orthogonal dual: proof

`Langlands.Stabilization.Global.evenFixedCentre` proves
[`EvenFixedCentreStatement`](EvenCentre.md). Fix a group $\Gamma$, a natural
number $m$ and $\eta:\Gamma\to\mathbb Z^\times$, nontrivial if $m=0$. Write
$B$ for the complex form `Langlands.Endoscopy.EvenOrthogonal.form m 1` on
$V=\mathbb C^{2m+2}$ and $\widehat H$ for its special orthogonal group `dual m`.
The proof shows that an element $z\in\widehat H$ that is central and fixed by
every `twist m η γ` acts on $V$ as $c\cdot\mathrm{id}$ with $c^2=1$. It also
shows the converse for the two scalar signs, and then counts.

Each of the two hypotheses on $z$ is used in only one dimension range. In
dimension two only the fixedness under the swap is used. In dimension at least
four only centrality is used. The hypothesis on $\eta$ enters only when $m=0$.

## The two scalar signs

The map $v\mapsto -v$ preserves $B$. By `LinearMap.det_smul` its determinant
is $(-1)^{\dim V}$, and $\dim V=2(m+1)$ is even. It therefore gives an element
$n\in\widehat H$ acting by $-1$ (`exists_neg`). A scalar $c\cdot\mathrm{id}$
commutes with every linear map. Hence it is central in $\widehat H$. By
`MulAut.conjNormal_apply`, `twist m η γ` is conjugation by
`component m 1 (η γ)` inside the full orthogonal group, and this fixes scalars
as well (`scalar_mem`). This proves the implication from right to left in the
second assertion.

## Dimension two

Let $m=0$. Since $\eta\ne1$ there is $\gamma$ with $\eta(\gamma)=-1$. Then
`twist 0 η γ` is conjugation by `epsilon 0 1`, which acts by the linear
reflection `reflect` negating the coordinate `inr none`. This reflection is an
involution, and `epsilon 0 1` is its own inverse. So fixedness of $z$ under
`twist 0 η γ` says that $z$ commutes with the reflection. The lemma
`binary_scalar` treats such elements.

Write $e_x,e_y$ for the coordinate vectors at `inl none` and `inr none`, so
that $B(v,w)=2(v_xw_x-v_yw_y)$ (`binary_form`). Then $e_x$ is fixed by the
reflection and $e_y$ is negated. Commutation therefore forces the
$y$-coordinate of $ze_x$ and the $x$-coordinate of $ze_y$ to vanish, so $z$ is
diagonal with entries $a,b$. Preservation of $B(e_x,e_x)=2$ gives $a^2=1$. The
determinant of `LinearMap.toMatrix'` of $z$ is $1$ and equals $ab$ by the
$2\times2$ formula `binary_det`. Hence $b=b\,a^2=a\,(ab)=a$. Comparing the two
linear maps on the standard basis gives $z=a\cdot\mathrm{id}$.

## Dimension at least four

Let $m\ge1$, so $\dim V=2m+2\ge4$.

**An orthonormal basis** (`exists_orthonormal`). The form is symmetric, so we
are outside the alternating case. It is nondegenerate by
`Langlands.Endoscopy.EvenOrthogonal.form_nondegenerate`. Thus
`EpsilonHermitianForm.exists_orthogonal_basis` gives an orthogonal basis
$(b_i)$ with every $B(b_i,b_i)\ne0$. Since $\mathbb C$ is algebraically closed
(`IsAlgClosed.exists_pow_nat_eq`), choose $r_i$ with
$r_i^2=B(b_i,b_i)^{-1}$. The rescaled basis $(r_ib_i)$
(`Module.Basis.unitsSMul`) satisfies $B(b_i,b_j)=\delta_{ij}$.

**Signed permutations** (`exists_signed`). Let $\pi$ be a permutation of the
index set and $s$ a family with $s_k^2=1$ and
$\operatorname{sgn}(\pi)\prod_k s_k=1$. The matrix obtained from the diagonal
matrix of $s$ by permuting its rows by $\pi$ defines, via
`Matrix.toLinearEquiv`, a linear automorphism with
$b_j\mapsto s_j\,b_{\pi^{-1}(j)}$. It preserves $B$ on pairs of basis vectors,
hence everywhere (`EpsilonHermitianForm.mem_isometryGroup_of_basis`). Its
determinant is $\operatorname{sgn}(\pi)\prod_k s_k=1$ by `Matrix.det_permute`,
`Matrix.det_diagonal` and `LinearMap.det_toLin`. So it lies in $\widehat H$.

**Central elements are scalar** (`scalar_of_basis`). Let $z$ commute with all
of $\widehat H$. Write $\langle u,v\rangle=B(u,v)$, and note that every
$g\in\widehat H$ satisfies $\langle gu,gv\rangle=\langle u,v\rangle$ and
$gz=zg$.

- *Off-diagonal entries.* Let $i\ne j$. Since there are at least three indices,
  choose $k\notin\{i,j\}$. Let $g$ negate $b_i$ and $b_k$ and fix the other
  basis vectors ($\pi=1$). Then
  $\langle zb_i,b_j\rangle=\langle gzb_i,gb_j\rangle
  =\langle z(-b_i),b_j\rangle=-\langle zb_i,b_j\rangle$, so
  $\langle zb_i,b_j\rangle=0$.
- *Diagonal entries.* Let $i\ne j$. Take $\pi$ the transposition of $i$ and
  $j$ and $s$ equal to $-1$ at $j$ and $1$ elsewhere, so that
  $\operatorname{sgn}(\pi)\prod s=(-1)(-1)=1$. The resulting $g$ sends $b_i$
  to $b_j$. Then
  $\langle zb_i,b_i\rangle=\langle zgb_i,gb_i\rangle=\langle zb_j,b_j\rangle$.

Let $c$ be the common value of $\langle zb_i,b_i\rangle$. By symmetry of $B$,
the linear forms $\langle\,\cdot\,,zb_i\rangle$ and
$\langle\,\cdot\,,cb_i\rangle$ agree on the basis, both being
$b_l\mapsto c\,\delta_{li}$. Nondegeneracy then gives $zb_i=cb_i$
(`Nondegenerate.ext_right`). So $z=c\cdot\mathrm{id}$, and
$1=\langle b_i,b_i\rangle=\langle zb_i,zb_i\rangle=c^2$.

`central_scalar` applies this with the basis above, whose index set has
$2m+2\ge3$ elements.

## Counting

From $c^2=1$ follows $c=\pm1$ (`mul_self_eq_one_iff`). This gives the second
assertion. Hence the fixed centre is the set $\{1,n\}$. The elements $1$ and
$n$ differ, since they send $e_x$ to $e_x$ and to $-e_x$ respectively. So
`Set.ncard_pair` gives `Nat.card` equal to $2$.

## Declarations

Public: `Langlands.Stabilization.Global.evenFixedCentre`.

Private: `apply_comm`, `ext_of_apply`, `form_symm`, `card_index`, `exists_neg`,
`scalar_mem`, `binary_cases`, `binary_det`, `binary_form`, `reflect_apply`,
`reflect_reflect`, `binary_scalar`, `exists_orthonormal`, `exists_signed`,
`scalar_of_basis`, `central_scalar`.

## Dependencies

- `Langlands.Stabilization.Global.EvenCentre` (the statement).
- `Langlands.Endoscopy.Classical.EvenOrthogonalGeometry` (`form_nondegenerate`).
  Through its imports it also supplies `Langlands.LinearAlgebra.EpsilonHermitian.Witt`
  (`exists_orthogonal_basis`) and the isometry group lemmas of
  `Langlands.LinearAlgebra.EpsilonHermitian.Basic`.
- Mathlib: `LinearAlgebra.Matrix.ToLinearEquiv`, `Analysis.Complex.Polynomial.Basic`
  (algebraic closedness of $\mathbb C$), `Tactic.LinearCombination`.
