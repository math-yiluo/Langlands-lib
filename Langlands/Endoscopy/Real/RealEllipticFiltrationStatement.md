# Negative simple entries for a type D Kostant section

## Support at a wall

Use the two isotropic axes of each plane, indexed by the two summands of
`EvenOrthogonal.Index m`. The grade $d$ on the first summand takes values
$m,m-1,\ldots,1,0$, with zero at `none`. The opposite axis $i^*$ has grade
$-d(i)$. Thus there are two middle axes of grade zero. `Lower A` means that
every nonzero entry $(i,j)$ of $A-1$ satisfies $d(i)<d(j)$. `Isometry A` is
the equation $A^t J A=J$ for the pairing $J$ interchanging the two summands.

For a positive coroot $a=e_p\pm e_q$ the chosen negative coordinate has
column $c$ the first axis of $p$ and row $r$ the first axis of $q$ for a
difference, the opposite axis of $q$ for a sum. The grade difference
$d(c)-d(r)$ is the height of $a$. Write $s$ for the permutation interchanging
$r,c$ and also $r^*,c^*$.

`RealEllipticFiltrationStatement` states that for every $m$, every $a$ of
height one and every lower isometry $A$ with $A_{rc}=0$,
\[
  (A-1)_{ij}\ne 0\quad\Longrightarrow\quad d(s i)<d(s j).
\]
This is the support condition for a simple reflection on the kernel of the
negative simple coordinate. The file proves the orthogonality calculations
that explain the special role of the middle plane. `Isometry.two_terms` isolates
the two endpoint contributions in the column pairing when all intermediate
terms vanish. In degree difference one there is no intermediate grade, so
`mirror_zero` kills $A_{c^*r^*}$. When $d(c)=1$ and $d(r)=0$, the entry
$A_{c^*c}$ might also lose strictness after the permutation. The intermediate
terms in the self-pairing of column $c$ are products through the two middle
axes, hence vanish by $A_{rc}=0$. `opposite_zero` then divides by two. The
statement itself includes the comparison of the permuted grades and is not
proved here.

## From matrix entries to rank one factorizations

The application is to the negative section of Kottwitz, *Transfer factors for
Lie algebras* (1999), §4, in particular Lemma 4.3. For the splitting term see
Kaletha–Mezo, [arXiv:2605.06922v1](https://arxiv.org/abs/2605.06922v1), Lemma
6.10.5, in the setting of AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix E.1.

`AtLeast` filters matrices by row grade minus column grade for an arbitrary
grading. Multiplication adds lower bounds. Consequently matrices that raise
grade strictly after subtraction of the identity have additive entries in
degree one. `section_entry` proves that multiplying on either side by such
matrices leaves the lowest allowed entries unchanged. For a section supported
in degrees at least $-1$, this gives invariance of its degree $-1$ entries
under upper unipotent conjugation. With the opposite grading, `diagonal_entry`
computes the degree one entry of $A D A^{-1}$ for $D$ diagonal. The product
$(A-1)D(A^{-1}-1)$ has degree at least two, and the degree one entries of $A$
and $A^{-1}$ cancel. The result in position $(r,c)$ is $A_{rc}(D_{cc}-D_{rr})$.

`Model.coordinates` constructs `EllipticKostant.Coordinates` conditional on
`RealEllipticWordStatement` and the support statement above. It uses a vector
representation and an equivariant matrix description of the Lie action.
For each wall the subgroup `radical` is the kernel in the negative unipotent
group of the indicated matrix entry. Removing a lower transvection with this
entry gives the required factorization. `Monomial.transport` reads the matrix
identity $Q A=B Q$ with $Q$ monomial to transport zeros of $A-1$ to $B-1$.
The support statement then gives the lower triangular condition on the
conjugated kernel. Detection of membership in the negative unipotent group
is assumed only for conjugates of its elements, allowing a central kernel of
the representation. The model also supplies triangularity and preservation of
the form, the rank one actions, the diagonal data along the word and the
pinned section entries. This calculation does not construct those geometric
inputs.
