# Trace normalization of Haar measure in boost coordinates

For signature parameter \(r\) in rank \(n\), put \(p=\min(n,r)\) and
\(q=n-p\). The measure `signatureBoostCrossMeasure` is Lebesgue measure
in the real and imaginary entries of the complex \(p\times q\) block.
Give each definite signature group Haar measure at trace scale one in
its exponential chart, and transport it to the corresponding matrix
unitary group. The resulting product with the cross measure, mapped
into `signatureUnitary n r` in boost coordinates, is Haar by
`SignatureBoostStandardHaar`.

A coordinate box in the assembled basis maps to the product of a
rectangular Lebesgue box and two compact exponential boxes. Its normalized
mass tends to the product of the two compact Gram volumes. The boost chart
has the exponential derivative, so `ExponentialDensityChart` identifies
the same limit with the exponential Haar scale times the full trace
Gram volume. The calculation in `SignatureBoostGram` gives that volume as
\(2^{pq}\) times the product of the two compact Gram volumes. The compact
Gram volumes are positive by nondegeneracy of their trace pairings.
Cancelling them gives the exponential Haar scale \(2^{-pq}\).
