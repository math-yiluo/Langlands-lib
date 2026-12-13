# Comparison of the two rank-two constituent lifts

`IsRankTwoLinearSequence χ X Z` says that $X$ and $Z$ are the irreducible
socles of the ordinary principal series for $\chi$ and its reversal,
respectively, and that there is a short exact sequence
$$0\longrightarrow X\longrightarrow I(\chi)\longrightarrow Z\longrightarrow 0.$$
This is the ordinary counterpart of the sequence in
`IsRankTwoExceptionalSequence`. It includes no assumption about lifting.

Under the covered induced character formula and the diagonal cocycle
hypotheses, `rankTwo_lift_identity` gives the admissible character identity
for a full genuine principal series and the ordinary induction attached to
its parameter, including when the inductions are reducible. The two formulas
`rankTwo_principal_star` and `rankTwoLinearPrincipal_transform` give the
same value by uniqueness in `IsRankTwoPrincipalStarValue.unique`.
Multiplication by the nonzero discriminant factor recovers the lifting
identity.

Suppose $0\to S\to I(P)\to L\to 0$ is the genuine exceptional sequence
and the ordinary sequence above is given for the parameter of $P$.
`rankTwo_exceptional_lift_iff` proves that $S$ lifts to $X$ if and only if
$L$ lifts to $Z$ under the same hypotheses. The two socle embeddings on
each side imply admissibility of the end terms. Subtracting either pair
from the full inductions by `HasKPCharacterLiftIdentity.sub` gives the
character identity for the other pair. Irreducibility and the genuine
coefficient action then give `IsKPCharacterLift`.
