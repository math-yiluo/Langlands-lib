# Maximal split apartments along rational Levi inclusions

`maxApartmentLevi` proves `MaxApartmentLeviStatement`. Let $j$ be the inclusion
of the Levi and let $t$ be the maximal split torus given by `M.MaxApartment`.
The proposed torus in the ambient group is the composite of $t$ with $j$.

By `leviCentralizerCharacterization`, the Levi is the centralizer of the
image of its split component. That component factors through $t$ by
`IsSplitComponent.exists_commFactor_of_isMaximalSplitTorus`. Consequently
`torusCentralizer_le_of_factor` puts the centralizer of the composite inside
the Levi. This suffices for maximality by
`IsMaximalSplitTorus.comp_of_torusCentralizer_le_range`, since every larger
split torus would lie in this centralizer.

For the apartment condition, a geometric point of the chosen split torus
maps to a point of the Levi chart torus. `Chart.Restricts.torus_reverse`
then expresses its image under $j$ as a point of the ambient chart torus.
