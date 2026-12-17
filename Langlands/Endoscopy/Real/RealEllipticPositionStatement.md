# The open Bruhat cell for a type D Kostant section

This is a matrix argument for the normalization of a diagonalizer in the splitting invariant computation of Kottwitz, *Transfer factors for Lie algebras*, Lemma 4.3. It gives a route through the vector representation for the real even orthogonal comparison of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1. The statement on the normalizer and the reductions below are derived linear algebra.

## Normalizer statement

Use the basis of paired isotropic axes indexed by `EvenOrthogonal.Index m`, with $m+1$ pairs. The form pairs each axis with its opposite. The torus has entries $a_i,a_i^{-1}$ on the two members of each pair, with each $a_i$ an arbitrary complex unit. `RealEllipticPositionStatement` states that an isometry $Q$ of determinant one satisfying $Q D(a)=D(b) Q$ for some $b$ for each $a$ has monomial support. Its permutation commutes with exchange of paired axes and has sign $+1$. This includes the single-pair case $m=0$.

The reason is that the coordinate characters of this torus are distinct. All nonzero entries in a given row must have the same column character. Invertibility therefore gives a permutation. Pairing the columns for opposite indices forces the permutation to preserve opposite pairs and forces their two multipliers to have product one. The determinant is then just the sign of the permutation. This module states the normalizer assertion and proves the following consequences, retaining the assertion as a hypothesis where used.

## Bruhat position

`position` applies to a monomial intertwiner $Q A=B Q$ with even signed permutation $\pi$. Suppose $A$ has only strictly lower entries off the diagonal for the grading of `EllipticFiltration`, and $B$ has nonzero entries on every negative root of height minus one. The inverse permutation must preserve the strict inequalities of grades on these simple edges. `fixed_ordinary` uses the consecutive differences and the two edges of the fork. The latter force a positive grade on the image of the last ordinary axis, while the former force the ordinary grades to descend from at most $m$. Upper and lower induction thus give every grade exactly. All the ordinary axes are fixed. `EvenSigned.fixed` excludes a transposition of the two remaining axes by the sign condition.

## Lifting to the group

`VectorTorus` specifies a representation into the special orthogonal group, with the indicated diagonal weights on the spin torus and kernel lying in that torus. For $m>0$, assuming `RealEllipticSpinStatement`, `project_surjective` takes a square root of the product of the vector coordinates in $\mathbb C^\times$. Consequently every element normalizing the spin torus acts by a matrix satisfying `Normalizes`. Conversely `diagonal_form` and `VectorTorus.toral` show that a group element with diagonal monomial image lies in the spin torus.

In `Realization.normalize` assume the indicated opposite Bruhat cover with normalizer subgroup, an injective equivariant realization of Lie elements as matrices, triangular images of the two radicals, and detection of the negative radical on conjugates of its members. Let $H$ be diagonal, and let $Z$ have grade at least $-1$ with all negative simple entries nonzero. Write a diagonalizer as $g=u d v$, so $d$ takes $v\cdot H$ to $u^{-1}\cdot Z$. The former is lower triangular with no off-diagonal entry at equal grade. The latter retains the prescribed grade $-1$ entries by `EllipticFiltration.section_entry`. The position calculation forces $d$ to be toral. It fixes $H$ and conjugates $v$ into the negative radical. Thus $g=x\iota(y)$ with $x$ a product of the two unipotent factors in positive then negative order and $x\cdot H=Z$.

The result uses the opposite cover as an input. `RealEllipticBigCellStatement` states such a cover for a reductive Borel pair under the specified radical hypotheses. The proof here does not assume an identification of matrix entries with the support of an abstract root pairing.
