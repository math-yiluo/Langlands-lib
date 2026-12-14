# A uniform bound for the rank-two power parameters

`rankTwoTraceBound F n` is the reciprocal of the norm of the real nonzero scale of `KPRankTwoCartanCoefficient`, computed at the uniformizer of the local field data. It depends only on the field and the covering degree.

`KPPrincipalSeriesCharacter.rankTwoSphericalPair_bounds` assumes the normalized integral splitting, the Hilbert symbol or its inverse at coupling parameter zero, the primitive root and power conditions, and tameness (absolute value of the degree one and nonzero residue). Suppose a unitarizable genuine smooth representation embeds into the normalized principal series of $P$ and has a nonzero integral fixed vector. Then the two uniformizer parameters of $P$ satisfy `RankTwoMoments.Hermitian`. Writing $s$ for their sum and $d$ for their product gives
$$
|d|=1,\qquad d\overline{s}=s,\qquad |s|\leq \texttt{rankTwoTraceBound}\ F\ n.
$$

The proof maps the fixed vector into the induction. This forces the ambient central character to be trivial on the integral part of the centre. Tame torus maximality and the Hilbert pairing laws give the fixed-line hypothesis through `eq_smul_of_fixed_normalizedIntegral`. Pull back the functional of `KPRankTwoPrincipalFunctional` along the embedding. The lifted integral group has compact open image and the model satisfies `kpCover_recursion`, so `rankTwo_cartanCoefficient` expresses the normalized unitary coefficient as the real scale times $s$. The two axes of the lattice character give the prescribed parameters. Finally `rankTwoSphericalPair_coefficient` gives the determinant norm, the bound for the coefficient and its conjugation identity. Cancelling the scale gives both conclusions for the sum.
