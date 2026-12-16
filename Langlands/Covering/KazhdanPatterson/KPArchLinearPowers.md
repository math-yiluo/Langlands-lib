# Normalized powers on the infinite adelic linear group

`infiniteCoordinates K r` identifies the general linear group over the
infinite adele ring with the finite product of the groups over the infinite
completions. The forward map evaluates the entries at each place. The
inverse assembles both the matrices and their inverses entry by entry.
Evaluation respects matrix multiplication, and continuity on the unit group
is checked on both matrices.

For a totally complex number field, `archLinearPower` is the product of the
matching `ComplexPlace.linearPower` tests in these coordinates, with a
common Haar measure on the complex matrix model. For any Haar measure on
the infinite adelic linear group, `archLinearPower_scaled` gives a single
positive scale $a$ for all choices of the radii. The index-zero test is
continuous, compactly supported and self-adjoint under inversion and
conjugation. Its $(j+1)$-fold convolution equals $a^j$ times the test at
index $j$. The proof applies `exists_scaled_tensor` to the inverse coordinate
isomorphism and the local normalizations `ComplexPlace.linearPower_scaled`.

The tests are real and nonnegative by `archLinearPower_nonneg`. For any
compact subset, `exists_archLinearPower_pos` chooses one family of radii
making all these real parts strictly positive throughout that set. It
applies the local detection bound on each compact coordinate image and
multiplies the positive local values. These properties allow the same
archimedean test family to detect classes throughout a sequence of powers.
