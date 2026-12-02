# Unlinkedness of unitary isobaric complex-place parameters

`Langlands.Automorphic.isobaricComplexParameterUnlinked` proves
`Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement`. For unitary isobaric
data over a number field with compact adele quotient, every attached aggregate parameter
at a complex place is pairwise unlinked. The pairwise condition includes characters from
the same constituent and from constituents of any two ranks.

The proof chooses a cuspidal realization of each constituent in the enumeration supplied
by the aggregate parameter. Unitarizability gives a unitary central character for each
realization. `cuspidalUnitaryContragredientExistence` supplies actual contragredients with
unitary central characters, and `exists_cuspidalComplexPlaceParameter` supplies their
parameters at the chosen place. Applying `complexPlaceContragredientParameterReduction`
to `complexPlaceParameterIrreducible` and `complexStandardPairingParameter` identifies
each contragredient list up to permutation with the original list mapped by inversion.
Thus if \(d\) and \(e\) belong to two constituent lists, the pair factor of the first
constituent with the contragredient of the second includes the block \(de^{-1}\).

Write each character's two exponents as \(x=t+l/2\) and \(y=t-l/2\), with weight \(l\)
and exponent \(t\). If the two characters are linked, the differences
\(p=x_d-x_e\) and \(q=y_d-y_e\) are integers with \(pq>0\). The proof reverses the order
of the characters and their constituents when both differences are positive. In the
resulting order \(p,q<0\), the block \(de^{-1}\) has weight \(p-q\), and its Gamma shift
\(t+|l|/2\) equals \(\max(p,q)\). At \(s=-\max(p,q)\ge 1\) the shifted argument is zero.
`complexLFactor_isPole` gives a zero of the pair denominator from that block, since the
denominator is a product of the reciprocal Gamma factors. This contradicts
`cuspidalArchimedeanPairRegularity` for the chosen ordered pair of realizations.

Membership transfers from the aggregate list to the concatenated constituent lists
along the supplied permutation. For each pair of members the proof extracts the two
constituent indices and applies the same contradiction. This proves pairwise unlinkedness
in the aggregate list directly.
