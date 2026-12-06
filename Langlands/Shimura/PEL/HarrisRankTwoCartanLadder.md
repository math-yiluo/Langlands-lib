# The ladder of Cartan eigenvectors in a positive rank-two summand

This module concerns a representation `P : RealRepresentation D C` of the
Harris group in rank two, when every real place of the totally real field
equals the distinguished place, so that there is a single real place.
There the multiplier-one subgroup is a unitary group of signature
\((1,1)\), while the norm-one slice \(|\nu| = 1\) of the similitude
multiplier \(\nu\) also contains the coordinate swap of multiplier
\(-1\). Write \(H\), \(E\) and
\(F\) for the actions of the Cartan, raising and lowering elements of the
standard \(\mathfrak{sl}_2\)-triple on the finite vectors.

`HarrisRankTwoCartanLadderStatement P S` states: if `P` preserves its
Hilbert inner product on the entire norm-one slice \(|\nu| = 1\)
(`P.IsUnitaryOnNormOne`) and \(S\) is a nonzero subspace of the finite vectors that
is stable under the compact and Lie actions and lies in the span of the
\(H\)-eigenvectors with positive real eigenvalues, then there are a real
\(r > 0\) and a nonzero \(x \in S\) with \(Hx = rx\) and \(Fx = 0\), such
that for every \(k \in \mathbb{N}\) the vector \(E^k x\) lies in \(S\), is
nonzero, satisfies \(H E^k x = (r + 2k) E^k x\), and
\[
  F E^{k+1} x = -(k+1)(r+k)\, E^k x .
\]
These are the relations of a lowest-weight module for
\(\mathfrak{sl}_2\) with lowest weight \(r\), in the normalization
\([H,E] = 2E\), \([H,F] = -2F\), \([E,F] = H\) of the triple.

`harrisRankTwoCartanLadder` proves the statement. The proof uses
`cartan_symmetric` and `exists_weight_in_stable` from
`Langlands.Shimura.PEL.HarrisPacketDecomposition` to obtain a nonzero
real weight vector in \(S\). Repeated application of \(F\) lowers the
weight by \(2\). Weight spans of disjoint sign conditions are disjoint for
a symmetric operator, so an iterate whose weight is nonpositive vanishes,
and the last nonzero iterate is a lowest vector \(x\) of positive weight.
The relation \(FE = EF - H\) and induction on \(k\) give the displayed
formula for \(F E^{k+1} x\). Since \((k+1)(r+k) > 0\), induction shows that
every \(E^k x\) is nonzero.
