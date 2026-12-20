# Transport of the central shift to a new representative

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, uses an inner identification after changing η to yηy⁻¹.
`DiagramShiftTransportStatement` treats the restriction to the twisting
Levi when the two connected centralizers are related by an isomorphism q
over the ground field. It uses the original covering group and map followed
by q. This is an identification of the target Levi, with no choice of an
extension of q to an isomorphism of the two larger centralizers.

The fields are of characteristic zero with K an algebraic closure of F.
For a shift `D`, `DiagramPinned.moved` uses `GaloisPinningData.transport`
to put a pinning on the target of q with the same torus and transported
inclusion. There is a shift `D'` with the same cocharacter identification.
The conditions `Based` on the covering comparison and `RationalChamber`
on the target are preserved. Writing t for the differential of q, a
central vector Z transports the barred vector for `D` exactly when tZ
does for `D'`. For every covering Lie vector X one has

$$D'.\mathrm{shift}(tZ,X) = t(D.\mathrm{shift}(Z,X)).$$

For the torus comparison take maps u and v of the two groups into M with
v ∘ q = c ∘ u. Here c is an automorphism of M acting over K by conjugation
by yd, with d in the geometric image N of u. These are the relations
supplied by `UnramifiedTwistComparisonStatement` in its setting. Starting
with a torus transport at the identity for u, one gets a transport at y
for v **with the cocharacter map of the moved shift**, and the geometric
image of v is yNy⁻¹. In particular, any initial correction a in N combines
with d on the right of y in the order da. This supplies the two group
comparisons used in `DiagramDescentTransportStatement`.
