# The Chevalley origin in a supplied split apartment

Given a Galois-compatible pinning after extension from `k` to `ℓ` and a surjective
integer-valued valuation on `ℓ`, `ChevalleyOrigin.transportedApartment` transports the
pinning's Chevalley apartment across its torus isomorphism to the base-changed torus.
Provided this torus is split maximal in the connected reductive group, uniqueness of the
split apartment class identifies the transported apartment with any supplied class `D`
for the same order. The definition `ChevalleyOrigin.origin` gives the transported
Chevalley origin as a point of `D`.

`origin_rootCoord` and `origin_simpleRoot` compute its value as the additive order of
the parameter in a Chevalley root coordinate and in a supplied normalized simple-root
map, respectively. The proofs use preservation of valuation evaluation by torus transport
and the pinned Chevalley valuation formulas.

This construction expresses the pinned Chevalley valuation used in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Construction 6.1.21 and §7.9.2, in the
coordinates of the given torus and apartment.
