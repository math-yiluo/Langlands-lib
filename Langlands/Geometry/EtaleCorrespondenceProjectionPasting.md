# Pasting correspondence pullbacks with specified projections

`correspondenceProjectionIso` compares two successive inverse images of a
coefficient system with the inverse image along an arrow equal to the
composite. The pasting theorem reduces the equalities of projections and
applies `correspondenceCoefficient_paste`.

When both legs are refined by the same arrow, the triangle comparison
identifies restriction of the refined coefficient with restriction along
the composite projection. The proof applies the triangle pasting law to
each leg and uses naturality at the original coefficient.

`inverseImageIsoCancel` gives the reverse coefficient comparison for a
scheme isomorphism. Its further pullback along a commuting triangle
satisfies the identity obtained by pasting with the isomorphism and using
naturality in the coefficient sheaf.
