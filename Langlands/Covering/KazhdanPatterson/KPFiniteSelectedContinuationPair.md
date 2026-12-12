# The pair of finite selected local continuations

`KPFiniteSelectedContinuationPairStatement` applies to a scalar vector of a
finite principal series at a selected place. The opposite lifts project to
the same simple transposition. The two central characters are specified by
adelic characters with reciprocal root-power Hecke characters. The norm of
the forward Hecke character is the real power \(\beta\) of the idelic norm,
and the selected Haar measure gives the ring of integers mass one.

The forward normalized continuation satisfies the selected integral identity.
For a fixed forward parameter in the common strip, untwist the forward value
by the local height at the reflected parameter. The continuation on that
fixed input uses the inverse restricted representative and the reciprocal
root character. At the reflected parameter it gives the original twisted
scalar vector multiplied by the absolute value of the covering degree divided
by the residue cardinality raised to the root conductor.

The proof uses `kpFiniteNormalizedSelectedIntegral` on each side and clears the
shifted Euler denominator using its nonvanishing in the right half-space.
`kpFiniteNormalizedSimpleInverse` gives a vector in the Weyl-transformed
principal series and the inverse identity. By `kpFinitePlaceFlatTwist` this
vector has untwisted scalar value equal to the forward value divided by the
reflected local height. The local cover equivalence takes the inverse restricted
representative to the inverse lift. The mass-one hypothesis simplifies the
inverse scale.
