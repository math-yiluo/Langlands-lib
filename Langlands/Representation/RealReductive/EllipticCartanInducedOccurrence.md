# Inducing a prescribed elliptic Cartan coefficient

`HasPrescribedIdentityComponentCartanNumerator` specifies that the local
Weyl numerator is a nonzero scalar multiple of the prescribed seed's
alternant over the Weyl subgroup of the identity component. Its domain is the
regular ρ-cover above the intersection of the Cartan subgroup with the
identity component of the zero group.

`exists_induced_ellipticCartanCoefficient` starts with an irreducible
unitary representation of that component and a regular character meeting
this condition. The local formula determines its action on the central
Cartan subgroup in the identity component. Induction with the resulting
central character gives an irreducible unitary constituent on the zero group,
which extends trivially across the split component. The theorem returns
the isometric embedding on restriction, together with a regular character
and a nonzero coefficient of the prescribed seed.

The inducing representation occurs in the restriction of the constituent.
The finite-index regular-character comparison expresses the constituent
character on the identity component as a nonzero multiple of the sum of
the conjugates of the inducing character. Representatives in the Cartan
normalizer express this sum in terms of Weyl transport. The component-average
coefficient lemma then uses the prescribed central character and the
absence of a negative-signature stabilizer to obtain the nonzero coefficient.
