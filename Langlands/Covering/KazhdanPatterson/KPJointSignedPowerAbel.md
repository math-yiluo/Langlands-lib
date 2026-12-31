# Matching the signed Abel periods on rational diagonals

For a `SignedWordPair` with ordinary and covering tests $F,U$,
`coverAbelPeriod` is the value at the identity of the rational
periodization of `splitCoverAbelTest` with constant weight one. Its
argument is the diagonal root $t$. The covering kernel uses $t^n$.
Both this period and `abelPeriod` use the same additive and compact
Haar measures.

Assume split scalar matching at all infinite places. When the two entries
of $t^n$ are distinct, `splitPower_integral_eq` uses the product
comparison at a sufficiently large finite selection and an orbit
evaluation for the root centralizer measures. Transport to the diagonal
centralizer gives equality of the integrals for $F$ and `splitPowerTest`
of $U$. The simultaneous Abel change of variables in `KPJointSplitLiftAbel`
uses a common positive constant, which cancels.

Assume also signed mass cancellation at the selected infinite place,
the radial model there and unitarity on triangles. If the entries of
$t^n$ coincide, the covering kernel is the Jordan test at the common
power. It has a rational root, hence a local root at that place.
`coverAbel_collision` uses integrability of this kernel, Fubini and
`cover_jordanCancellation` on the additive slices. The ordinary
integral vanishes by the split collision theorem for distinct root
entries and by `linear_jordan_zero` for scalar roots.

Thus `signedAbel_regular` compares the two transforms for every regular
rational root. Separating the regular and scalar terms of both
periodizations and comparing each summand gives `coverAbelPeriod_eq`.
This comparison concerns the unweighted transforms on rational points.
