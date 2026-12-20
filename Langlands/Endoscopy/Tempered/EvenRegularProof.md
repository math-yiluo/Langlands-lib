# Proof of the even orthogonal conjugation formula

`Langlands.Endoscopy.EvenOrthogonal.evenRegular` proves
`EvenRegularStatement`, the trace and diagonal calculation of
[Atobe et al., Appendix D.5, pp. 191–192](https://arxiv.org/abs/2410.13504v3).

Use `Sum.swap` to exchange paired coordinates. The row of a simple
vector cannot be the swap of any of the selected columns. The pair of
row and column determines the index, even at the fork. Expanding the
trace with `Matrix.trace_single_mul` gives two contributions of one for
matching indices and zero for distinct indices.

Scale every coordinate by `regularEntry` over the ground field. The
entries on paired coordinates multiply to one and the two middle
entries equal one. Thus multiplication by the swapped entries gives the
inverse, the rational pairing is preserved, and the determinant of this
diagonal matrix is one. `mem_special_iff` places the map in the special
orthogonal group. Extension of scalars carries the entries to the same
powers of two. The diagonal commutes with the basis change on the middle
plane, whose invertibility follows from `sourceStatement`.

For every selected row $a$ and column $b$, the diagonal entries satisfy
$D_a=2D_b$, including the two possible middle columns. Taking reciprocals
gives the same ratio on the reflected pair. Thus $DY_i=(Y_i/2)D$ for
each transposed vector. Distribute the products over the sum and cancel
$D$ against its inverse using its determinant.
