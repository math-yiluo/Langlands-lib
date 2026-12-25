# Proof of torus functoriality

`torusFunctor` proves `TorusFunctorStatement` following the restriction
of cochains in Kaletha, *Covers of reductive groups and functoriality*,
arXiv 2209.14357v2, Proposition 2.2.3, pp. 13–14.

Restriction is continuous on the analytic dual and intertwines the
Galois actions. It preserves the two cochain identities and takes the
compact bound for a cochain to a compact bound for its restriction.
The resulting homomorphism on the discrete groups of bounded pairs is
continuous. On the kernel of the differential it restricts ordinary
cocycles, so ordinary naturality gives the defining equation for the
point in the target evaluation pullback. The map is continuous on the
product coordinates by continuity on points and Pontryagin duality.

Its coordinates give the required projection and kernel equations,
using that the base map sends the identity to the identity. Equality
of the two coordinates, tested on every bounded pair for the second
one, gives uniqueness. The last character equation follows by applying
ordinary naturality to the second factor, since the evaluation factor
already agrees by construction.
