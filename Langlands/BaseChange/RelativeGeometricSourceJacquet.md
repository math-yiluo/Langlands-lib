# Unnormalized geometric source coefficients

`geometricSourceRelJacquetEquiv` identifies the half-modulus twist of the
geometric source coefficient with the unnormalized relative Jacquet module
of the original inducing representation. This accounts for the normalization
of the geometric terms in Rogawski's Lemma 8.2(a).

The outer half modulus is trivial on the inner radical. The equivalence
therefore first removes the inverse outer twist on the coinvariant carrier
and then identifies the refined and relative coinvariant quotients. It sends
the class of a vector to the class of the same vector. On the Levi action,
the half modulus of the composed refinement contributes the inner half
modulus and the restriction of the outer one. These cancel the inverse
half modulus in Jacquet normalization and the inverse outer twist.

`twistedDistribution_geometricSource_eq_relJacquet` lifts this comparison
to the induced representations. Both σ-operators on the quotients send a
class to the class of the original coefficient operator applied to the
vector, so the quotient comparison intertwines them. The twisted
distributions agree by relative induction congruence.
