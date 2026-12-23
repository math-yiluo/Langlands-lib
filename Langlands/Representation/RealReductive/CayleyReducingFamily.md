# Reducing families and imaginary outer induction

`HasReducingFamily` requires zero exponent and a full `CorootFamily` on
a Cartan with the prescribed split part. The family must have connected
centralizers of all proper initial segments, parity eigenvectors in the
coefficient and a connected discrete series in the coefficient whose
trace-dual vector is the specified compact vector. The order of the family
matters for connectedness. The positive roots of the given parabolic pair
play no role in these tests.

Suppose the family has length $m>0$, the group realizes its full real
points, and the coefficient is an irreducible discrete series of the zero
Levi. The inducing Cartan gives a compact Cartan of this zero Levi and
hence cuspidality. The empty prefix gives connectedness of the ambient
group. `exists_orderedRegular` selects another chamber respecting the
order of the coroots. There `CorootFamily.IsAdapted.hasLimitSumAt`
gives an orthogonal Hilbert sum of $2^m$ unitary irreducible limits with
a common parameter regular on compact roots. Use
`exists_isometryEquiv_withRegular` to transport these same summands to the
original induction. The trace-dual vector of the common parameter is still
a series vector of the original coefficient. The fine induction sum follows
by `HasLimitSumAt.hasFineInductionSum`.

For the more general `hasCayleyDecomposition_of_zeroLeviFamily`, let $S$
be the inducing pair with imaginary exponent and $P$ another pair whose
split part is contained in that of $S$. Assume a reducing family of length
$m>0$ for the inner induction in the zero Levi of $P$. Thus the exponent
vanishes on the inner split part and may be nonzero on the split part of
$P$. Assume also that the Levi of $P$ is the whole group or that the
ambient commutant has complex dimension at most $2^m$.

The family gives connectedness of the zero Levi of $P$, which therefore
realizes its full real points by
`zeroLevi_isConnectedRealPoints_of_connectedSpace`. Choose a chamber for
$S$ by `exists_lexRegular` giving priority to the regular element of $P$.
That element lies in the closed chamber, and the inner family conditions
are unchanged. Apply the preceding fine sum theorem inside the zero Levi.
Use `finrank_commutant_withRegular` to transport the dimension condition,
then `hasFineInductionSum_of_zeroLeviParabolic` to lift the sum in stages.
Finally `hasFineInductionSum_of_withRegular` returns the sum to the original
chamber with $2^m$ terms. `hasCayleyDecomposition_iff_exists_fineInductionSum`
supplies the singular coroot data for the transformed decomposition.
