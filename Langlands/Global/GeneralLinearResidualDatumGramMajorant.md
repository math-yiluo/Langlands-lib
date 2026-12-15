# A Gram upper bound sufficient for residual datum recovery

For a family of vectors $v(y)$ indexed by real block heights, `HasHeightShiftMajorant v P`
asks for a finite measure on complex tuples that works for all finite sums
$$
\left\|\sum_y c_y v(y)\right\|^2 \le
\int \left|\sum_y c_y \exp(-\textstyle\sum_i z_i y_i)\right|^2\,d\nu(z).
$$
The real parts must be uniformly bounded almost everywhere and each tuple must
satisfy `HasHeightReflection` almost everywhere. Each point of positive mass
must satisfy $P$ under every permutation of its entries.

`HasHeightShiftMajorant.of_pairing` shows that if pairing with one vector
realizes the exponential with exponent $s$, then $P(s)$ holds. Write a member
of `heightShiftAlgebra` as a finite linear combination and use Cauchy–Schwarz
to bound its evaluation at $s$ by the square integral inequality with the extra
factor given by the squared norm of the paired vector. Apply
`HasBoundedSquareEvaluation.heightShift_atom` to obtain a point of positive mass
in the permutation orbit of $s$.

`projectedDatumPacket` uses the incomplete Eisenstein series on the norm-one
quotient with profile translated by the projection of $y$.
`HasHigherDatumGramMajorants` asks for the estimate for such packets from at
least three split-trivial blocks with irreducible admissible presentations.
Here $P$ asks that the detecting realizations twisted by the indicated norm
powers have residual Speh shape. The measure can depend on the section and
profile, and no discrete summand occurs in this hypothesis.

`residualSpehDatum_of_datumGramMajorants` is a conditional reduction. For higher
packet detection, `exists_datumNormTwists_class_match` identifies the given
cuspidal classes up to permutation with a family twisted by height exponents.
`exists_normalized_datumProfilePairing` realizes their character as a pairing
against the projected packets for one profile. The estimate for that profile
therefore gives Speh shape, which transfers across the permutation. Finally,
`residualSpehDatum_of_higherPacketDetection` handles the other case under
`HasEqualPairContinuation`. This argument proves neither the Gram upper bound
nor the equal-rank continuation hypothesis.
