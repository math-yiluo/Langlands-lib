# Independence of the transfer sum

`adelicTransferTrace` proves `AdelicTransferTraceStatement` for the
ordered sum of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, volume II, X.5.7 (1), p. 1215.

`TransferTests.exists_match` constructs a match at any allowed level
where the input test has the required outside units. The `represent`
field of `TransferTests` gives a finite tensor representative,
`MatchingFamily.Inputs.exists_at` gives a matching tensor and the `lift`
field supplies the corresponding test on the stable side.
`adelicUnitTest` shows that the input test has outside units at all
sufficiently large finite sets of places, so a match exists eventually.
By the definition of `MatchingFamily.Matches`, each such pair gives an
adelic match (`TransferTests.IsMatch.adelic`).

For two adelic matches the graph theorem `MatchingFamily.Inputs.matches_iff`
identifies both stable orbital classes with the transfer of the same
ordinary class. This is where the unit matching input in the restricted
tensor transfer is used. The `kernel` field of `TransferTests` therefore
puts the difference of the two vectors of character values in the span
of the vectors of stably null products.

`TransferTests.trace_congr` passes from this to traces. To each vector
in the span it attaches a family of inner sums indexed by infinitesimal
characters, with outer sum zero. For a null product, `adelicTestTypes`
gives test types containing it, and finiteness of the semi-finite
combination at those types makes each inner sum finite. Absolute
convergence at those types gives the outer sum, and stability makes it
zero. Addition and scalar multiplication preserve
both assertions, which proves the claim by span induction. Uniqueness of
the inner sums identifies the family for the difference vector with the
difference of the two trace families. Uniqueness of the outer sum then
gives equality of the traces.

Finally `adelicUnitSum` identifies the sum at the match chosen in
`TransferTests.transfer` with its trace, so this value agrees with the
trace at every adelic match. The same summation result at any other
allowed finite match gives the claimed finite support, absolute
convergence and sum.
