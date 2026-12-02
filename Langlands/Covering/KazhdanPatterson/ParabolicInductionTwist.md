# Twisting normalized induction from a covered Levi

For a closed Levi decomposition `P = U M` and a smooth ambient character
trivial on `U`, `ClosedSemidirect.Character.normalizedInductionTwistIso`
identifies the ambient twist of normalized induction with normalized induction
of the twist by the restricted Levi character. The covariance representations
agree after twisting because the value of the ambient character on `u m`
is its value on `m`. The comparison on induced functions multiplies their
values by the ambient character, using `Induction.smoothInductionTwistEquiv`.
The original radical character and the half modulus occur on both sides.

For the Kazhdan–Patterson construction, the canonical lift of a standard
unipotent radical projects to a subgroup with determinant one. Indeed its
linear image has identity Levi projection, and the determinant is the product
of the Levi block determinants. A smooth ambient character trivial on the
ambient determinant-power preimage is therefore trivial on the lifted
radical. The normalized induction of a genuine Levi twist has the same
irreducibility as the original normalized induction by the comparison and
invariance of irreducibility under a scalar twist. The result follows from
the normalized induction construction in Kaplan, Lapid and Zou, §5.1,
and their convention for determinant twists in §4.1.
