# Compact transfer from a regular element of a common Cartan

Let $Q$ be a theta-stable parabolic with real Levi $L$. Suppose compact
Cartan subalgebras for $L$ and the ambient group are given, identified by
the actual inclusion, with the required real form on the Levi side and
containing the compact factor of the character Cartan on the ambient side.
`VoganThetaParabolic.compactTransferOfRegular` constructs the data of
`VoganCompactTransfer` from an element of the ambient compact Cartan on
which the nonzero compact roots have real nonzero values and the compact
roots of the nilradical have positive values.

The proof uses the following consequences of the theta-stable parabolic
and the common Cartan.

* The complex compact algebra inclusion is injective by the Levi projection.
  A nonzero Levi weight vector therefore gives a nonzero ambient weight vector
  for the transported functional. This proves regularity on the Levi side.
* The nilradical is preserved by the compact Levi group and by brackets with
  the Levi algebra. The compact group action commutes with the complexified
  Cartan involution. Bracketing with a fixed vector of that involution
  preserves its negative eigenspace. Intersecting with this eigenspace proves
  both stability conditions on the noncompact part of the nilradical.
* `positive_on_nilradical_of_grading` gives the required strict signs at the
  grading element whenever it belongs to the ambient compact Cartan. Indeed
  a nonzero root vector in the nilradical is a grading eigenvector in the
  sum of the strictly positive eigenspaces. Its eigenvalue must be one of
  these positive numbers. Regularity on the remaining roots is a separate
  condition.

These are internal consequences of the compact transfer definition in
`Vogan.CompactTypes`. The construction does not assume that the parabolic
itself was built from a particular character.
