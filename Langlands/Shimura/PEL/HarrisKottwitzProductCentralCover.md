# The scalar cover of the Harris signature product

The scalar cover at one place multiplies a scalar circle matrix by a
determinant-one matrix. Taking the product of those covers and using
`harrisSignatureProductEquiv` gives `harrisSignatureCentralCover` from the
product of the scalar circles and `HarrisDetOneProduct` to the Harris unitary
group. Reordering the coordinates is a homeomorphism. The cover is proper
because each place cover is proper, and in positive dimension it is an open
quotient because each place cover is an open quotient. Properness and
surjectivity also give the Haar pushforward theorem.

The kernel criterion applies `mem_signatureUnitaryCentralCover_ker_iff` at
each place. Each circle coordinate is an \(n\)th root of unity and the
determinant-one tuple is its inverse scalar tuple. Hence a commuting pair of
actions on the scalar and determinant-one products descends uniquely when the
actions agree on each scalar-root tuple. The proof uses the quotient group by
the cover kernel. It applies to monoid-valued actions, including actions by
bounded linear operators.
