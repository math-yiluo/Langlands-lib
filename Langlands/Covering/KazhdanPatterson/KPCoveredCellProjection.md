# Normalized multiplicities detecting a tame lift fibre

For a tuple $z$ and a finite multiset $m$ of tuples of the same length,
`kpCellProjection z m` is the complex number
$$
  \frac{\operatorname{mult}_m(z)}{|\operatorname{Stab}_{S_{r+1}}(z)|}.
$$
The denominator `kpWeylCount z` counts the occurrences of $z$ in the full
Weyl multiset. This internal normalization accounts for repeated entries.

Fix an order-one uniformizer and a bicontinuous isomorphism from a $p$-adic
field model to the local field. `kpTupleLinearSeries_cellExponents` computes
the exponents of the transported tuple series. The isomorphism preserves
order, so `kpCellExponents_transport` reduces the claim to the computation
of the Borel Jacquet multiset by `principalSeries_borelJacquetMultiset`.
For an ordinary automorphic object transported up to equivalence,
`kpCellProjection_linear` applies the same transport to
`kpCellExponents_count_opposite`. For a tuple in opposite weight order,
the projection is one exactly on its spherical spectrum and zero elsewhere.

`kpCellProjection_covered` treats the twisted Steinberg model of rank at
least two in characteristic zero, with odd tame degree, the Hilbert pairing
or its inverse, Mezo assumption one, the stated coprimality for the center,
and normalized integral splitting containing the cell level. Assume a genuine
tame tuple series is irreducible and lifts to the corresponding ordinary
tuple series. For any irreducible admissible genuine representation lifting
to this same target, `IsKPCharacterLift.cellExponents` gives the full Weyl
multiset and hence projection one. Conversely, if the tuple occurs,
`kpCoveredCellEquiv` identifies the representation with the given genuine
series. Transport of its lift along this equivalence gives the desired lift.
Thus the projection is zero off the lift fibre. This direction needs no
ordering of the tuple.
