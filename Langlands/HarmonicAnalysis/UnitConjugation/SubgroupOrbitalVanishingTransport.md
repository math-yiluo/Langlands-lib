# Transport of regular subgroup orbital vanishing

`SubgroupOrbitalVanishingTransportStatement` states that regular orbital
vanishing for an open normal subgroup \(\Gamma\) is preserved by translation
by a central element, dilation by a nonzero field scalar, and cutoff on a
clopen \(\Gamma\)-invariant set. `subgroupOrbitalVanishingTransport` proves
these assertions with independent universes for the field and the algebra.

A homeomorphism carrying one orbit map to another identifies their
centralizers, so the two integrals use the same subgroup orbit cell
in the quotient. The proof uses `orbitMapVanishingWith_iff_of_homeomorph`
with restriction to that cell as the operation on the measure. Central
translation and nonzero scalar dilation are such homeomorphisms and preserve
regularity. On each subgroup orbit, cutoff on an invariant clopen set either
keeps every test value or makes every test value zero.

These are subgroup versions of the transport and cutoff operations in
Harish-Chandra's proof of regular orbital density, *Admissible invariant
distributions on reductive p-adic groups* (1999), §3, printed pp. 17–29.
