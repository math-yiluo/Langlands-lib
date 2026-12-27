# Product of three prescribed smooth Weyl integrals

Let \(a:S\to P\), \(b:P\to Q\) and \(w:S\to Q\) be Weyl lifts.
`WeylLift.IntegralData.ProductLaw` asserts existence of smooth meromorphic
normalized families for three prescribed sets of integral data. It also
requires every such choice of families to satisfy
\[
 C(t)F = B(a t)(A(t)F)
\]
as functions on the group, whenever all three arguments are regular. Here
\(a t\) denotes `a.parameter t`. The second operator starts at the
transported representation. `ProductLaw.imaginary` specializes the equality
at every purely imaginary parameter, including zero.

`WeylLift.EntireFactor` records a unit-valued function on the complex dual
whose complex value is holomorphic everywhere. The regular set in
`IsMeromorphicOn` is the whole space. Constant units give examples.

`RootSpectrum.productLaw` derives the law for compact representatives from
irreducibility and unitarity, Cartan-paired bases with a nonzero scale,
trace axes and the adjacent wall tests. It assumes a right defect \(e\)
between the composite lift and \(w\). The entire factors must satisfy
\[
 f(t)g(a t)=k(t)e.\mathrm{scalar}.
\]
For each lift, the prescribed measure must be a positive multiple of
the indicated root volume. On some nonempty open set, that multiple
times the prescribed scalar must equal the corresponding entire factor
times the root multiplier. The three comparison sets can differ.

The proof obtains one smooth normalization from `exists_smooth` and
uses `Matches.normalizes` on each of its three multiplied families.
`Normalization.composes` gives their product, using `system_of_tests`.
`Composes.of_integrals` then transfers the equality to arbitrary
realizations, even when their regular sets differ.
`productLaw_of_factors` derives the displayed unit identity by applying
`liftScalar` at each \(t\) with the specified compatible factor and
character data. The wall tests and the comparisons remain hypotheses
in both forms of the result.
