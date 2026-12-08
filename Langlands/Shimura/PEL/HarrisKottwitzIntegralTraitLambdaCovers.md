# Integral torsor diagram for a single coefficient place

The kernel of the lattice action modulo the \(r\)-th maximal-ideal power defines a normal tame level. `cmHarrisTameLambdaLevel_subgroupOf` identifies the quotient of the original tame level by that normal level with the congruence quotient. The construction `cmIntegralTraitLambdaCovers` uses this identification to transport the finite étale torsor action onto the congruence quotient at each exponent.

The transition is the represented forgetting map. A representative \(g\) maps to the class of the same element at the coarser exponent. Both deck maps are then represented by \(g^{-1}\), by `cmIntegralTraitTameTorsor_ρ_mk`. The forgetting map has transporter \(1\), so the two composites have the same transporter and their images on the trait agree. The finite geometric torsor property transfers through the group equivalence at each exponent.
