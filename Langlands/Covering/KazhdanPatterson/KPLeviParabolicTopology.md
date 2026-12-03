# Topology of parabolics inside covered Levis

`kpStandardRadicalEquiv` is the continuous group isomorphism from a
linear standard radical to its canonical lift, with inverse given
by projection. `continuous_kpStandardProjection` computes the
linear right radical factor from the block diagonal projection,
lifts that factor, and removes it by right multiplication. This
gives the Levi projection on the covered parabolic and proves
continuity. Restriction gives continuity for parabolics inside a
covered Levi.

`kpStandardUnipotent_isLimitOfCompactSubgroups` in
`CoverLeviParabolicGeometryProof` gives compact containment for the
lifted standard radical. The theorem
`kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups` restricts
this property to the closed covered Levi.

The integral group supplies a compact coset cover of the linear
parabolic quotient. `kpStandardParabolic_hasCompactCosetCover` pulls
the compact set back along the finite-kernel projection and uses
that the covered parabolic is a full preimage. For \(I\subseteq K\),
the radical of the parabolic for \(K\) lies in the parabolic for \(I\).
The continuous Levi projection of the parabolic for \(K\) then
gives a compact coset cover of the restriction to \(\widetilde M_K\).
`kpStandardParabolic_subgroupOf_compactQuotient` obtains compactness
of the quotient from this cover.
