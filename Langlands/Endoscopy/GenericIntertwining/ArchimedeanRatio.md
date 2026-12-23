# Relative Weyl lifts and smooth induction

Fix a source parabolic pair \(S\) and lifts \(a:S\to P\), \(b:S\to Q\)
and \(c:S\to T\). The ratio \(r_{ab}\) uses the representative
\(\widetilde b\widetilde a^{-1}\), with its induced maps on the zero Levi
and split algebra. The representative determines both maps by conjugation.
For the split algebra the proof uses injectivity of its exponential via
the split coordinate. Hence \(r_{aa}\) is the unit lift and
\(r_{ab}^{-1}=r_{ba}\).

For inducing data \((\sigma,t)\) at \(S\), transport by \(a\) followed
by \(r_{ab}\) gives the same Hilbert representation and twist as transport
by \(b\). `ratioOperator` uses these equalities to identify the targets,
leaving the underlying section functions unchanged. The parameters vary
on the split dual of \(S\). Meromorphic tests pull back along
`parameterEquiv`, and smooth continuity is preserved under the target
identification. `RegularSystem.ofRatios` therefore assembles a regular
system from the pairwise families with `RegularOnImaginary`.

The source of the second factor in a product also needs identification.
`MeromorphicFamily.changeSource` transports the family by equality of the
inducing data and base parameters, preserving the integral and normalization
properties. `ratioOperator_comp` compares ordinary composition after the
identifications with `Product.join` for any given product chart of the
three ratios. The representative equation for the chart and
\(\widetilde r_{ac}=\widetilde r_{bc}\widetilde r_{ab}\) force its zero
Levi correction to be one. The comparison then follows on underlying
functions from the transport formulas.

These are formal consequences of the `WeylLift` conjugation laws and the
fixed-picture tests. The exact product of representatives here is specific
to ratios. A separate comparison is required for independently prescribed
representatives.
