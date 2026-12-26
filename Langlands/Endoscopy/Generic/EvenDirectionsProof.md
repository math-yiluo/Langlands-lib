# Proof of principal conjugation and the character formula

The theorem `Langlands.Endoscopy.Generic.evenDirections` proves
`EvenDirectionsStatement` of `Langlands.Endoscopy.Generic.EvenDirections`:
there is a homomorphism \(a : F^\times \to\) `evenPoints m d` whose
conjugation multiplies the \((i,j)\) entry of every matrix by
\(t^{2l_i}/t^{2l_j}\), where \(l\) is `level`, and near \(0\) in the Lie
algebra coordinates the conjugates \(z = a(t)\exp(X)a(t)^{-1}\) satisfy the
unipotent and opposite subgroup tests in terms of the entries of \(X\) and
the Whittaker character takes the value
\(\psi(t^{-2} c \sum_i X_{\mathrm{left}(i),\mathrm{next}(i)})\) on them.

## The principal torus

The private definition `torus` takes the diagonal matrix with entries
\(t^{2l_i}/t^{2m}\). The levels of an axis and its mirror sum to \(2m\)
(`level_mirror`), so the entries of a mirrored pair multiply to one. With
`EvenShift.gram_row`, which says that the Gram matrix pairs each axis only
with its mirror, this shows that the diagonal matrix preserves the Gram
matrix. Its determinant is one: the product pairs each left axis with its
mirror, and both middle entries are \(t^{2m}/t^{2m} = 1\). Multiplying by
diagonal matrices on both sides gives the prescribed conjugation formula.

## The subgroup tests near the origin

Reordering the axes by `Comparison.coordEquiv` (as the algebra equivalence
`Matrix.reindexAlgEquiv`) commutes with the exponential, since the defining
series is transported term by term through the corresponding continuous
linear equivalence. The private lemma `support` pulls back the neighborhood
of \(0\) given by `exponentialSupport` (the published proof of
`ExponentialSupportStatement`) along this change of coordinates. On it, for
every transitive relation \(R\) on the axes, \(\exp(X) - 1\) vanishes off
\(R\) exactly when \(X\) does.

Conjugation by \(a(t)\) multiplies each entry by a nonzero scalar and fixes
the diagonal, so \(z - 1\) and \(\exp(X) - 1\) have the same zero pattern.
The membership formulas of `evenDatum` express both subgroups by zero
patterns of \(z - 1\) off a relation in the levels; applying `support` to
the transitive relations "strictly increasing level" (for the unipotent
subgroup) and "weakly decreasing level" (for the opposite subgroup) gives
the two tests on \(X\).

## The character formula

If \(z\) lies in the unipotent subgroup, then \(X\) vanishes whenever
\(l_j \le l_i\), so the reordered matrix is strictly upper triangular. It is
nilpotent by `SplitBC.Pinned.upper_nil`, so by `exponentialSupport` its
exponential agrees with the finite exponential, and
`SplitBC.Pinned.exp_entry` identifies each entry just above the diagonal of
\(\exp(X)\) with the corresponding entry of \(X\) (the private lemma
`adjacent`; `next i` has position \(i + 1\)). Each pinned pair
`(left i, next i)` raises the level by one (`level_next`), so the
corresponding entry of \(z\) is \(t^{-2} X_{\mathrm{left}(i),\mathrm{next}(i)}\).
Pulling the common factor \(t^{-2}\) out of the sum in the character
formula of `evenDatum` gives the stated value.
