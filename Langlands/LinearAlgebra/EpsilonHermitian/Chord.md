# An elementary isometry between vectors of equal length

For an $\varepsilon$-Hermitian form $h$ on a left vector space over a
division ring with involution, suppose

$$
h(v,v)=h(w,w),\qquad p=h(v,v-w)\ne 0.
$$

`Langlands.EpsilonHermitianForm.chord` is the linear equivalence

$$
T(x)=x-f(x)(v-w),\qquad f(x)=h(x,v-w)p^{-1}.
$$

It carries $v$ to $w$, fixes $(v-w)^\perp$ pointwise and belongs to
`h.isometryGroup`. The difference may itself be isotropic. In particular,
the construction works for two isotropic vectors paired nontrivially by a
symmetric, alternating or Hermitian form. It requires neither a dimension
bound nor nondegeneracy of the whole form.

## Derivation and proof

This is an internal construction for reducing isotropic flags by isometries
that preserve a lattice. The formulas use the first-variable linearity
of `EpsilonHermitianForm` from `Langlands.LinearAlgebra.EpsilonHermitian.Basic`.
The hyperplane perpendicular to the difference is chosen because its vectors
pair equally with $v$ and $w$. To send $v$ to $w$ while fixing the hyperplane,
write $x=z+av$ with $z$ in that hyperplane. Solving for $a$ gives $a=f(x)$
with the inverse on the right. Thus $T(x)=z+aw$. Expand the form on two
such decompositions. The two mixed terms are unchanged by orthogonality,
and equality of the two self-pairings handles the last term. Moreover
$h(w,w-v)=h(v-w,v)\ne 0$ by symmetry of the zero relation. Reversing
$v$ and $w$ therefore gives the inverse on the same decompositions.

If $L$ is a submodule over a subring $O$, the difference lies in $L$ and
$f(L)\subset O$, then $T(L)\subset L$. With the reverse coefficient condition
as well, `chord_mem_iff` yields $T(x)\in L\iff x\in L$. This formulation
allows a common nonunit factor in the pairings, as can arise over dyadic
fields.

## Coordinates

Over a commutative field in finite standard coordinates, `chordMatrix`
is the invertible matrix with this action. Its inverse is the corresponding
matrix for the reversed pair. Writing $f$ as a row of values on coordinate
vectors gives the matrix $I-(v-w)f$. The matrix determinant lemma in
Mathlib gives `chordMatrix_det`, with value $1-f(v-w)$. If $h(v,w)=h(w,v)$,
then $f(v)=1$ and $f(w)=-1$, so the determinant is $-1$. This last condition
holds in particular for symmetric forms.
