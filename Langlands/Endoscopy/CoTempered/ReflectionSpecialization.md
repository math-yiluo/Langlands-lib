# Specialization of the maximal Weyl operators

`MainDiagram.ReflectionSpecializationStatement` derives the analytic step
of AGIKMS, Theorem 6.5.1, Step 4 (pp. 115–117) in compact charts. It uses
the Weyl integrals of §1.7 with scalar multipliers supplied separately in
each direction. Any extra correction has already been included in those
multipliers.

Let $A$ be a compact series on an exponential line with continuous additive
slope and $w,b$ lifts whose product has representative one, allowing the
central discrepancy recorded by `LiftProduct`. The twice-translated Levi
action is identified with the original one by `returnCast`, the identity
on the inducing space. `returnOperator` composes the second family with
the induced identification. Write $R$ for the outgoing operator and $L$
for the resulting return operator.

The input `ClearedIntegral` in each direction gives a common denominator
for compact coefficients and a scalar times a realized Weyl integral on a
nonempty open region excluding zero. The regions may differ. Assume both
induced actions at zero are admissible and use a positive definite Hermitian
form on the inducing space and Haar measure to form the compact pairings.
Assume $L_sR_s=1$ and $R_sL_s=1$ near zero off zero, and adjunction of
$R_s$ and $L_s$ near zero along the punctured imaginary axis. In particular
there is no hypothesis on how the two operators were defined at zero.

The conclusion supplies `RegularWeyl` families in both directions agreeing
with the given ones at every nonzero parameter. They retain common
denominators, are holomorphic at zero in compact charts and satisfy
`MaximalReflection.Normalized` on the full parameter plane with the given
chambers and the reciprocals of the supplied multipliers as normalizers.
After applying the return identification, `SpecializedPair` gives
bijectivity of both operators at zero, both inverse identities, adjunction,
and preservation of the compact pairing by the outgoing operator.

The punctured laws are hypotheses here. The statement separates their
use in removing the singularity from their derivation from the same-Levi
relations and adjunction of integrals.
