# Compact Cartan occurrence on the zero Levi

For the Levi \(L=MA\) attached to a theta-stable Cartan, the elliptic
Cartan of \(L\) gives the compact Cartan of \(M\) after removing \(A\).
In the S14.7 Fourier coefficient argument, pull the compact-cover
character back to the elliptic cover. Genuineness is preserved, and a
negative-signature stabilizer upstairs would give one downstairs.

The criterion `HasZeroLeviCharacterData` records the resulting representation,
regular character, nonzero coefficient, and signed Weyl expansion.
The transport theorem takes an occurrence witness of the kind in S14.5(b) for
the pulled-back character. In the limit branch it also requires
nondegenerate limit data for the restricted representation and
unitarity on the zero group of \(L\) in the given Hilbert norm.
Apply the alternating expansion of S14.5(a) on \(L\), then transport
it and the nonzero coefficient through the cover equivalence.
Restriction carries a discrete series modulo the split component to
an irreducible discrete series on \(M\). In the limit branch the same
norm gives unitarity on \(M\). The trace identity uses the pushforward
of the Haar measure on the zero group of \(L\), and the split character
on \(M\) is trivial.

For a noncentral parabolic in split rank at most one, the full Levi
satisfies the same rank bound and every root of its elliptic Cartan is
compact. Absence of a negative stabilizer forces the differential to
be regular. The rank-one occurrence theorem supplies a discrete series
modulo the split component, and the rank-one alternating expansion
theorem gives its numerator.

The elliptic character expansion and occurrence criteria come from
Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
§41, Theorem 16, printed p. 96, and Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorems 12.7 and 12.26, printed pp. 436 and 460–467.
