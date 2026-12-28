# Testing the nonstandard comparison on a subspace

The last paragraph of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.9.7, p. 932, uses the freedom to prescribe the
first descended stable germ. The matching near the identity is that of
VII.5.9, p. 831. `NonstandardLiftingStatement` is a sufficient criterion
for this step in the product model of VI.5.6, pp. 698–699.

Suppose local transfer in both directions and common nilpotent parameters
are available. Assume the extension, support and finite slice conditions
on both sides. Let \(S\) be a complex subspace of pairs of group tests,
and let \(M\) be `Comparison.germPairs`, the span of pairs of extensions
of products matching near the nilpotent fibre and of pairs with zero
exponential germs. `Comparison.Covers` means that every first product of
Lie algebra tests has an extension as the first component of some pair
in \(S\cap M\). Under this hypothesis, correspondence of the unipotent
tensors is equivalent to equality of the two coefficient evaluations in
the chosen Haar coordinates on \(S\cap M\).

In the application, `Ordinary.stableClass` passes first to the invariant
test quotient and then to the stable quotient. `Auxiliary.stablePairs`
is the span of pairs representing the two stable classes descended from
a common auxiliary test, as the test varies. If both unipotent coefficients
are stable, this subspace covers the first product germs in the above sense,
and the discrepancy vanishes on every auxiliary test, then the unipotent
tensors correspond.

The coverage hypothesis concerns the intersection. Neither a linear choice
of descended representatives nor a single matching product for each
second component is required. The criterion leaves the geometric lifting
and stability hypotheses to be established for a given descent.
