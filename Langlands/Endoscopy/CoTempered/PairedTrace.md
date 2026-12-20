# Binary Levi traces

These are the calculations behind the factorizations in
[AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Lemma 6.3.1, pp. 106–107. The product argument adapts the finite-family
calculation in `BaseChange.ExternalTensorTwistedCharacter` to the binary
group and ordinary tensor product of `Induction.BinaryTensor`.

On a pure tensor take the two simple functions for the individual
action integrands. Their fibres give measurable rectangles indexed by
the product of the two finite ranges. A rectangle with nonzero tensor
value has two nonzero factors, hence finite measure by the support
bounds. Summing the indicators gives the product integrand pointwise.
The product Haar measure of each rectangle is the product of the
individual measures. The finite sum thus gives the pure tensor of
the integrals.

For `twisted_tensor` compose the two integrated actions with the two
specified endomorphisms. The product operator factors through the
tensor product of the finite-dimensional ranges of these composites.
Cyclicity through that factorization and `LinearMap.trace_tensorProduct'`
give the product of the finite-rank traces. This uses the convention
\(\operatorname{tr}(\pi(f)A)\) of `BaseChange.twistedDistribution`,
equal by cyclicity to the order on p. 107.

For `twisted_translate`, left translation of \(h\) by
\(\epsilon^{-1}\) inserts \(\rho(\epsilon^{-1})\) on the left of
\(\rho(h)\). Moving that action to the right by cyclicity cancels
\(\rho(\epsilon)\). The resulting trace is the ordinary character at
\(h\), with no scalar change of Haar measure.

`gl_test` uses twisted-character interpolation for one irreducible
and a continuous involutive twist to attain the value one.
`separate_test` uses the same interpolation with identity twist to
prescribe all values on a finite injectively labelled family. The
smooth models are pairwise inequivalent because their irreducible
isomorphism classes are exactly the given labels. Both uses obtain
arbitrarily small stable compact open subgroups from finite order.
