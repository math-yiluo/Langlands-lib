# Comparison of local acyclicity on the varieties of vanishing cycles

`Langlands.AlgebraicGeometry.locallyAcyclicVanishingCyclesComparison.{u}` proves exactly
`Langlands.AlgebraicGeometry.LocallyAcyclicVanishingCyclesComparisonStatement.{u}` of the module
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport`.

Let `f : X ⟶ S` be a morphism of schemes, `x` a geometric point of `X` with values in an
algebraically closed field `Ω`, and `G`, `G'` abelian étale sheaves on `X` whose stalks at `x`
are zero. Suppose that for every geometric point `t` of the strict henselization `S_(x ≫ f)`
the inverse images of `G` and `G'` along
`pullback.fst (localAcyclicityStrictMap f x) t ≫ Scheme.strictHenselizationStructuralMap x`,
that is, their restrictions to the variety of vanishing cycles
`X_(x) ×_{S_(x ≫ f)} t`, are isomorphic. Then
`AlgebraicGeometry.Etale.IsLocallyAcyclicAtRelative f x G` holds if and only if the same holds
for `G'`.

## Proof

The private lemma `locallyAcyclic_of_comparison` proves one implication; the theorem applies it
twice, the second time to the inverse isomorphisms.

Fix `t`, and let `φ` be the given isomorphism of the two restrictions.

* Degree zero. The canonical map `localAcyclicityAlpha f x t G` goes from the stalk of `G` at
  `x`, which is zero, to the global sections of the restriction of `G`. If it is an
  isomorphism, the target is zero (`IsZero.of_iso`). Applying the global-sections functor
  `Sheaf.Γ` to `φ` shows that the global sections of the restriction of `G'` are zero as well.
  A map between two zero objects is an isomorphism (`isIso_of_source_target_iso_zero`), so
  `localAcyclicityAlpha f x t G'` is an isomorphism.
* Positive degrees. The cohomology group in degree `q` of the restriction of `G'` is isomorphic
  to that of `G`, through the image of `φ` under `DerivedCategory.singleFunctor _ 0` followed by
  `AlgebraicGeometry.Etale.cohomology`. So it vanishes when that of `G` does.

The proof uses only the definition of `IsLocallyAcyclicAtRelative`. Because the stalks are zero,
the degree-zero condition says only that the global sections on the variety of vanishing cycles
vanish, and both conditions depend only on the restriction of the sheaf to that variety.
