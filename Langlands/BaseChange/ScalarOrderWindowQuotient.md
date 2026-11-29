# Quotient measure from an integer order window

Let `o : G →* Multiplicative ℤ` be locally constant and let `z : G` have
positive image `m = (o z).toAdd`. Assume that `A = Subgroup.zpowers z`
is normal. The set `scalarOrderWindow o z` is the preimage of `[0,m)`
under the additive form of `o`. For the norm determinant order on `GL_n(E)`,
a scalar uniformizer from the base field has image `n [E : F]`. The
resulting set is the one underlying `Langlands.BaseChange.determinantWindow`
at that width.

Left multiplication by `z ^ k` adds `k * m` to the integer image of `g`.
Mathlib's `existsUnique_add_zsmul_mem_Ico`
(`Mathlib.Algebra.Order.Archimedean.Basic`) gives exactly one `k : ℤ`
that puts the image in `[0,m)`. Thus each coset meets the window once.
`QuotientGroup.continuous_mk` and `QuotientGroup.isOpenMap_coe`
(`Mathlib.Topology.Algebra.Group.Quotient`) make the restriction to the open window a
continuous open bijection onto `G ⧸ A`. This defines `scalarOrderWindowHomeomorph`.

The measure `scalarOrderWindowQuotientMeasure` pushes forward the restriction
of the ambient measure to the window. For `scalarOrderWindowQuotientMeasure_isHaar`,
the homeomorphism gives a compact lift of each compact subset of the quotient
within the window. Each nonempty open subset lifts to a nonempty open subset of
`G` within the window. The ambient Haar measure gives finiteness on the compact
lifts and positivity on the open lifts.

For invariance, the window and each of its right translates are fundamental
domains for the action of `A` by left multiplication. The unique representative
calculation gives `IsFundamentalDomain.mk'`. The preimage of a measurable quotient
set is `A`-invariant, so `IsFundamentalDomain.measure_set_eq` gives equal ambient
measures for its intersections with the two domains. Because `o` takes values in
an abelian group, the left and right translates of the window by a fixed element
coincide. Ambient invariance under each translation then gives the corresponding
quotient invariance. The fundamental domain lemmas are in
`Mathlib.MeasureTheory.Group.FundamentalDomain`. The translation identities
`measure_preimage_mul` and `measure_preimage_mul_right` are in
`Mathlib.MeasureTheory.Group.Measure`.
