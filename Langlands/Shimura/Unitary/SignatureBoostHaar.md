# Haar measure in rectangular boost coordinates

`signatureBoostHaarMeasure` pushes a product of an additive measure on
the rectangular block and a measure on the two ordinary unitary groups
through `signatureBoostTrivialization`.
`isHaarMeasure_signatureBoostHaarMeasure` proves that this is a left Haar
measure when the first factor is additive Haar and the second is multiplicative
Haar. Every left Haar measure on the split-signature group is a positive
multiple of this product in the stated coordinates.

For \(g\) in the group and a rectangular block \(B\), factor
\(gP(B)=P(g\cdot B)j(c_g(B))\), where \(j\) is the block diagonal inclusion.
In the iterated integral over \(B\) and \(k\), left multiplication sends the
second coordinate to \(c_g(B)k\), which preserves compact Haar measure.
`measurePreserving_signatureBoostAction` gives invariance of the first
measure under \(B\mapsto g\cdot B\). The homeomorphism transfers positivity
on nonempty open sets and finiteness on compact sets. Local compactness
and second countability follow from the product coordinates, so Haar
uniqueness gives the positive scalar comparison.
