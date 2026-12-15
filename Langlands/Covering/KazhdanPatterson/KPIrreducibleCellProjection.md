# Cell projection at an irreducible ordinary principal series

`kpCellOrdinaryModel` pulls an automorphic object on a $p$-adic field model
along the inverse of the bicontinuous field isomorphism used to compare
regular cells. This places the ordinary representation on the group where
the interpolated ordinary test is defined. Admissibility is preserved.

`kpBorelWeight_iff_spectrum` applies when the full principal series for the
target tuple $z$ is irreducible. Its spherical constituent is equivalent to
the series itself by irreducibility. If $z$ occurs in the Borel Jacquet
multiset of an automorphic object, `exists_embedding_of_borelJacquet_weight`
embeds the object in the series. The nonzero embedding is onto, so the object
has the prescribed spectrum. Conversely, uniqueness of the spherical
constituent identifies any object of this spectrum with the series. Its
Jacquet multiset is the full Weyl multiset, including $z$.

Thus `kpBorelCount_irreducible` gives normalized count one on this spectrum
and zero elsewhere, for any ordering of $z$. With an order-one uniformizer,
`kpCellProjection_linear_irreducible` transports this computation to the
local field by invariance of the cell exponents and the Borel Jacquet
comparison. `IsKPCellInterpolation.spectrum_trace` combines the computation
with the interpolated ordinary trace. Whenever the competitor's cell
exponents lie in the interpolation set, the trace is the mass of the cell
level on the specified spectrum and zero otherwise. This argument allows
the ordering supplied by an irreducible cuspidal principal series model.
