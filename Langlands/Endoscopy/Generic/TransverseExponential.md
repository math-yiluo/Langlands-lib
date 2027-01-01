# Exponential coordinates on the rational Lie algebra

`Transverse.exponential` uses a generating closed matrix representation
and the factorial estimate on a small ball from the local exponential
construction. The chart of `AmbientExponentialProof.exists_chart` gives
the rational exponential and identifies its image under the representation
with the matrix exponential. Precompose the chart with the given linear
equivalence. The differential of the representation is an embedding, so
`exponentialBounds` gives `ChartAddition` in the new coordinates. On the
overlap with the negative of the source, the convergent matrix exponentials
at opposite arguments multiply to one. Faithfulness gives the inversion
identity in the group.

`conjugateExp` uses naturality of the defining series under the inner
automorphism and the identification of its differential with the rational
adjoint action. `adjointSeries` tests the exponential on the adjoint
representation itself. In finite coordinates, applying the matrix to the
coordinates of a chosen vector and converting back is continuous linear.
This takes the matrix power series to the series of powers of the adjoint
endomorphism, by the tangent bracket formula and induction on the power.
