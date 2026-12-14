# The self-dual Harris lattice over the period integers

`periodReference` extends the prime-local lattice of the Harris datum along the inclusion of the base field into the unramified period field. The geometric embedding sends base integers into the unit ball. The extended lattice spans, and `reference_selfDual` applies naturality of the Harris trace pairing to the coefficient extension criterion.

The completed order preserves the original lattice. In the unramified matrix chart this supplies the central separator of `HarrisKottwitzPadicSeparator`. The right order is finite over the base integers, so the separator gives a trace-one element there. `referenceTraceOne` extends it to the period lattice.

The period integers agree with the valuation integers of a local field and hence form a compact discrete valuation ring. Given a second lattice with a nondegenerate alternating form for the same left adjoint, self-duality and a right translation identifying the lattices, `referenceIsometry` uses `regularOrderIsometry` to obtain a right translation that also identifies the pairings. Existence of the initial translation is a hypothesis.
