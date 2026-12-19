# From the original geometric test to both units

`projectedUnit` proves [ProjectedUnitStatement](ProjectedUnit.md). Apply the
infinitesimal coefficient function to `Lie.characterValue_comp` to get
functoriality. The hypothesis on the character values of the original
point implies positivity of $m$ by precomposition with `eT`.

[descentValuation](DescentValuationProof.md) gives `PositiveProjections`
for $m$ and $h$. The rank comparison `descent_rank_bounds` gives the
bounds for their two character lattices from that on the original lattice.
Apply `retainsUnit_of_projections` to both.

In this last lemma fix any of the indicated models and a projection for a
based datum $D$. Perfect duality and the given identification of character
lattices give the bound on the cocharacter rank of $D$. Both components
are positive by `PositiveProjections`. Now apply
[hyperspecialTest](HyperspecialTestProof.md) with the coordinate equations
for the cover. Its inverse image equality holds without the central term.
Its second conclusion uses the just-proved positivity of the central
component and gives both central membership and the translated lattice test.
