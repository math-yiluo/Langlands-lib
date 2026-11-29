# Intertwining computed inside an ambient subgroup

Let `Γ` be a subgroup of a group `G`. Results about coinduction are stated for an abstract
ambient group, and applying them inside a compact open subgroup such as `U¹(𝔄)` means passing
between subgroups of `G` contained in `Γ` and subgroups of the group `Γ`.

`toAmbient hK ρ` views a representation `ρ` of a subgroup `K ≤ Γ` of `G` as a representation of
`K.subgroupOf Γ`, through `Subgroup.subgroupOfEquivOfLe`.

`intertwines_toAmbient_iff` shows that for `x ∈ Γ`, the element `x` intertwines the two
transported representations inside `Γ` exactly when it intertwines the original ones inside `G`
(`Intertwines` of the module `RepresentationIntertwining`, BK93 §4.1). The intertwining domains
`x⁻¹K₁x ∩ K₂` correspond under the inclusion of `Γ`. An intertwiner is the same linear map on
both sides.

`intertwiningSpaceToAmbientEquiv` is the corresponding linear equivalence of the intertwining
spaces themselves. In particular they have the same dimension.
