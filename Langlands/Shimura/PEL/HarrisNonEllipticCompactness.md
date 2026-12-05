# Compact sets of conjugators for the Harris deformation

Module `Langlands.Shimura.PEL.HarrisNonEllipticCompactness`.

Write \(T\) for the slice centralizer of a member of the deformation with
simple spectra. The element `F₀.splitElement` acts by \(2\) and \(1/2\) on
the two isotropic eigenlines and by \(1\) elsewhere. It is semisimple.

`exists_compact_mul_cover_splitCentralizer` shows that the centralizer of
this split element lies in \(T K\) for a compact set \(K\). In the
distinguished eigenframe, a centralizing matrix acts by scalars on the
two isotropic lines and has a separate block on their orthogonal
complement. The product of the moduli of the two scalars is \(1\) by the
similitude equation and the norm-one condition. Left multiplication by
the inverse of `F₀.splitPoint r`, with \(r\) the modulus of the first
scalar, puts both moduli at \(1\). This split point belongs to \(T\). The
definite blocks have entries bounded by \(1\) in the eigenframes, so
after returning to the original coordinates the residual matrices lie
in a closed, bounded set. Compactness follows from
`isCompact_of_isClosed_of_pointMatrices_norm_le`.

`exists_compact_mul_cover_conjugators` gives a uniform estimate. For any
compact set \(L\) in the norm-one group, there is a compact set \(K'\)
such that, for all \(s\) sufficiently close to zero, every conjugator
carrying the normalized deformed point into \(L\) belongs to \(T K'\).
At the distinguished place, the split element is a polynomial in the
normalized deformed matrix. The two Lagrange interpolation terms select
the isotropic eigenlines, and their denominators stay nonzero near zero.
This gives a uniform bound on the conjugates of the split element
whenever the conjugates of the deformed point lie in \(L\). The split
element is the identity at every other place. The closed orbit
embedding of the split element gives a compact set in its centralizer
quotient. Compact lifting gives representatives in the norm-one group,
which are multiplied by the compact set from the first estimate to
obtain \(K'\).

These are compactness estimates in the eigenframe of
`HarrisNonEllipticDeformation`. The orbit and quotient steps use
`isClosed_normalizedOrbit`, `isClosedEmbedding_twistedOrbitFunction_id`,
and `leftQuotient_exists_isCompact_image`.
