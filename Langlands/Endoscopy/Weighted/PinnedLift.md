# Reflecting a normalized lift

Fix a split pinning over a field, with root maps `r` and lowering vector
`r.lowering`. A `CellLift r z Y C` records that \(Y\) belongs to the pinned
cell of a regular Cartan point \(z\) and that \(C\) carries its toral vector
to \(Y\) in the adjoint action. The lift is normalized by requiring a
factorization in \(U^+ U^-\). Such a lift exists by composing the negative
unipotent transport with the positive unipotent from the cell condition.

Assume the Weyl order is a unit. The proof of `normalized_unique` follows
`KostantLiftUnique`, using the toral centralizer theorem
`GeometricLie.mem_range_of_toralVector_fixed` from `WeylUnitCentralizerProof`.
The quotient of two lifts belongs to the torus. The positive unipotent
factors then differ by an element of the opposite parabolic, hence agree.
The remaining quotient belongs to both the negative unipotent and the torus,
so it is trivial.

Assume also that each simple coefficient is a unit. For a simple root \(a\),
`reflect` replaces \(z\) by its simple reflection and \(C\) by
\(C\,\mathrm{step}(r,a,a(z))\), keeping \(Y\) fixed. The proof adapts
`KostantCorrectionElimination` and `KostantCorrectionSimple`. It separates the
negative simple root factor from the lowering operation. The other terms
have positive wall degree and can be removed in order of increasing depth
by root groups common to the two negative unipotents, using `root_common`.
The filtration terminates because there are finitely many roots. Uniqueness
identifies the resulting lift with \(C\). The rank-one factorization in
`PinnedTransition` now gives the required normalization after reflection,
and `pinnedCell.translate` supplies the new cell condition.
