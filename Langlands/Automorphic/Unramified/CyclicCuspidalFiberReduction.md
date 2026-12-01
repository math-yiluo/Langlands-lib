# The cyclic cuspidal fibre from partial pair pole orders

`cyclicCuspidalFiberAtReduction` implements the argument at one cyclic
Galois extension \(E/F\) of number fields, with compact additive adelic
quotient of \(F\). Its premises concern only that extension and its lower
field \(F\): the fieldwise boundary statement
`CuspidalPairBoundaryNonvanishingAt.{uF, max uS uT} F`, a Hecke character
of \(F\) trivial on norms from \(E\) whose local uniformizer values have
the residue degrees above as orders at cofinitely many finite places, and
the two exact orders at one for same-rank partial pairs over \(F\). Its
conclusion is `CyclicCuspidalFiberAt.{uF, uE, uS, uT} F E`. Because the
analytic premises are stated for one lower field, the theorem applies to
any class of lower fields for which they are known, such as the totally
complex fields of `CyclicCuspidalFiberTCStatement`.
`cyclicCuspidalFiberReduction` applies the fieldwise theorem to each
extension, specializing the three premises of
`CyclicCuspidalFiberReductionStatement` to the given fields.

This is a reduction of the exact cyclic cuspidal fibre to the arithmetic order and partial Rankin–Selberg inputs used in Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter III, §§2–3, printed pp. 200–201 (PDF pp. 214–215). The registered source is `arthur-clozel-1989-base-change`, SHA-256 `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.

`CyclicCuspidalFiberReductionStatement` assumes the published partial pair existence and boundary nonvanishing statement, the existence of a norm-trivial character with the cofinite residue-degree orders, and the two exact orders at one for same-rank partial pairs. These are premises of the reduction. Its conclusion is the published `CyclicCuspidalFiberStatement` with independent field and presentation universes and without any unitarity hypothesis on the incoming realizations.

The proof chooses the actual realizations and presentations witnessing the two spectral attachments and uses the common unitary normalization. Universe lifting preserves their numerical spectra and permits use of a single factor universe in the partial pair statements. The actual unitary contragredient of the second normalized realization has a genuine presentation. Flipping its nonzero invariant pairing puts the contragredient relation in the orientation of the pole criterion. Both products use that same second presentation. Their first-argument presentations come from the given spectral attachments by actual twists. In particular, the self-pair pole criterion applies directly to the zero-power twist's own presentation.

The character is norm-trivial, so its degree-th power is one and its powers are unitary. At a cofinite set of places the order of its uniformizer value is a positive residue degree, dividing the global degree. The equality of residue-degree powers and the local cyclotomic identity give equal sums of orders for the cross and self products with one finite omitted set. The self product has a term of order `-1` at the zero power, and every self term has nonpositive order. If no cross term were a contragredient pair, each cross term would have order zero. Equality of the sums therefore yields a power for which the first normalized realization, twisted by that power, is a contragredient of the common second realization. Uniqueness of the full-operator contragredient identifies it with the second normalized realization.

Actual determinant multipliers commute by pointwise commutativity. Twisting both sides of the resulting equivalence by the inverse of the common normalizing character cancels that character. The remaining twist is a determinant multiple by a finite-order norm-trivial character. Transporting the finite-order determinant twist equations along the full-operator equivalence gives the conclusion for the original classes.
