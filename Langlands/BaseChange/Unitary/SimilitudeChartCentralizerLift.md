# Restriction of regular centralizer conjugations to a chart

The construction is an internal step for the associated centralizers of Kottwitz (1986, §4) and Clozel (1990, §6.1). `centralizerChart` identifies a twisted centralizer with the intersection of the chart subgroup and the corresponding ambient centralizer. Equivariance identifies the defining equations, and both directions are continuous by restriction.

For `lift_ordinary` the local regular conjugations preserve each multiplier, so their product restricts to the chart. For `lift_twisted` the product extends the multiplier tuple by scalars. The equivalence `extendScalars_mem_Cₑ_iff` ensures that it restricts in both directions. Each result gives a continuous group isomorphism with the specified multiplier and matrix formulas for any supplied family of conjugators.
