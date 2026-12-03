# Smooth specialization of the unit on strict charts

`isIso_strictChart_unit_of_smooth` proves that the rational ℓ-adic specialization unit is
invertible if the strict chart over `endStrictRing κ` is separated, quasi-compact and smooth,
where `κ` is a finite field of characteristic different from the prime `ℓ`.

The proof uses the invariance under change of strictly henselian trait in SGA 4½,
*Th. finitude*, Proposition 3.7. It first gives the chart an algebraically closed generic
field, then base changes its total space to the power series trait over `endConstants κ`.
The base change retains the given special fibre. Smoothness persists, and
`NearbyCyclesModel.IsTraitModelOver.isIso_unit_of_smooth` supplies invertible specialization
of the unit on the completed trait. The trait-change exchange is invertible at the unit
because its pullback to the geometric generic fibre is bounded constructible. Compatibility
of the exchange with specialization and reflection along pullback by the identity of the
special fibre give invertibility on the strict chart. The exchange of
`algebraicGenericFibreHom` gives the same conclusion for the separable generic model.
