# The group and Lie algebra discriminants of a regular matrix

`generalLinearGroupLieDiscriminants` compares the characteristic coefficients
used in the ordinary Weyl discriminant of `GL_n` and in the commutator
discriminant on its matrix algebra. At a regular semisimple matrix `g`, the
coefficient of `X^n` for the commutator by `g` is `D(g) det(g)^(n-1)`.

The commutator is the adjoint action minus the identity composed with right
multiplication by `g`. Right multiplication preserves the complementary
centralizer and image of the adjoint action minus the identity. On all
matrices its determinant is `det(g)^n`, by its action on the rows. On the
centralizer its determinant is `det(g)`, by evaluation on a cyclic vector.
The product formula for the determinants on the two summands gives
`det(g)^(n-1)` on the image, with `det(g) = 1` in rank zero. Both operators
vanish on the `n`-dimensional centralizer. The degree-`n` coefficient is
therefore the determinant of the negative of the restriction to the
complementary invariant subspace. Multiplicativity on that subspace gives
the comparison.

The computation compares the adjoint determinant on the group in Laurent
Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group* (1991), printed p. 105 (PDF p. 116), with the commutator
determinant in Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups* (1999), Introduction, printed p. 2 (PDF p. 17).
In the matrix model it uses right multiplication to identify the two
operators in the transverse directions with the displayed change of
determinant.
