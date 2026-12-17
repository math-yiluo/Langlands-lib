# Geometrically connected groups and Chevalley quotients

These auxiliary lemmas apply to the generic and specialization arguments for
the affine rank of a smooth commutative group. In `AffineRankFibre.qc`, a
smooth group with geometrically connected fibres over a quasi-separated base
is quasi-compact over that base. The residue fibres are smooth and connected,
hence quasi-compact by `GroupScheme.quasiCompact_of_smooth_connected`. The
criterion `RelativeIdentityComponent.quasiCompact_of_residueFibers` then
applies to the family.

`AffineRankFibre.quotient_at` takes a witness of geometric ranks $(a,t)$ on
such a connected fibre and supplies a homomorphism from the whole geometric
fibre to an abelian variety with smooth affine kernel of dimension $t$. It
applies `GeometricChevalley.on_component` to the identity of that fibre,
which presents its relative identity component by geometric connectedness.

`closed_iso` and `closed_comp` express the closed immersion property for
underlying scheme maps of group isomorphisms and composites of closed
immersions, using the forgetful functors and stability under composition.
