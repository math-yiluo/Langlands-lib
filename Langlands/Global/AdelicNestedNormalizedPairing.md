# Normalized pairings in successive Levi coordinates

Let \(P_I\subseteq P_Q\) be standard parabolics, and let \(L\)
be the corresponding intrinsic standard index in \(M_Q\).
Fix the ambient minimal Iwasawa compact and the minimal
Iwasawa compact obtained as its inverse image in \(M_Q\).
For an outer positive split point and an ambient compact point,
`normalizedRelativeLeviSlice` first evaluates the function at
those translates of an outer Levi point, then divides by the
half-modulus of the resulting parabolic Levi point before the
right compact translation.

`nestedNormalizedPairing` applies to two functions invariant
under left translation by the rational points of the ambient
inner Levi and with integrable ambient pairing integrand at the
sum of the outer and intrinsic split vectors. The inner normalized
pairing of their two slices, averaged over the ambient compact,
equals the ambient normalized pairing at that sum multiplied by
the intrinsic-to-ambient inner Levi quotient Haar scale.

The inner relative split point, intrinsic norm-one Levi point,
and induced compact point multiply to an outer Levi norm-one
point. The outer half-modulus therefore only sees the outer
split point. The inner and outer inverse squared half-moduli
multiply to the inverse squared ambient half-modulus by
`nestedSplitDensity`. The two relative split points multiply to
the point of the summed vector. The intrinsic inner Levi
isomorphism respects the ambient embeddings. Left rational Levi
invariance and commutation with the split point allow the
quotient representative to be replaced by the transported
representative. Left invariance of ambient compact Haar and mass
one of induced compact Haar then combine the two compact
integrations. The resulting measure-preserving map transfers
integrability and gives the equality by Fubini.

This is the normalized pairing calculation used with weak terms
in the successive Levi integration before (7.26). See P.
Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics 426 (2023), 109107, journal pp. 14–15, (3.5) and
(3.7), and pp. 29–30, (7.25)–(7.26).
