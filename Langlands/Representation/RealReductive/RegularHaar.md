# The regular set in the zero group

The regular set in the zero group is open and, for connected real points,
has full Haar measure. These are the regular-set assertions in
`CartanSubgroupStatement` and the measure-theoretic input in Wallach,
*Real Reductive Groups I* (1988), §2.4, printed pp. 62–63.

`zeroGroupToUnits` restricts the given linear realization to `⁰G`. The
restriction is a closed embedding since `⁰G` is a closed subgroup.
`isOpen_regularZeroGroup` pulls back the open regular set of `G` along the
inclusion.

`exists_isRegular_mem_zeroGroup_connectedComponent` uses the direct product
`⁰G × S ≃ₜ* G` for inner type, which holds for connected real points. Each
component of `G` has a regular point by the polynomial description of the
Weyl discriminant. Projecting such a point to `⁰G` preserves the adjoint
action, since the split factor is the exponential of a central Lie algebra
element. The projection is continuous and restricts to the identity on `⁰G`,
so it finds a regular point in the required component.

`ae_isRegular_zeroGroup` transports Haar measure to the closed linear
realization of `⁰G`. The polynomial Weyl numerator is analytic on the
ambient algebra and nonzero at the chosen point of each component.
`IsExpLieAlgebra.ae_ne_zero_of_analytic` gives Haar-nullity of its zero set
there. The numerator and the Weyl discriminant have the same zero set on
the unit group realization of `G`.
