# Weak étaleness of the generic points of the strict target trait

The theorem `Langlands.Henniart.Laumon.strictTraitGenericPointsWeaklyEtale`, in
`Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleProof`, proves
`StrictTraitGenericPointsWeaklyEtaleStatement` in universe `u`. For every field `k`, it gives
weak étaleness of both `Spec K^nr ⟶ S^nr` and `Spec Ω_s ⟶ Spec K^nr`, where
`S^nr = Spec R^nr` is the strict target trait, `K^nr` is the maximal unramified subextension,
and `Ω_s` is the separable generic closure.

The first morphism is the spectrum of the inclusion `R^nr ⊆ K^nr`. This inclusion gives
the algebra structure used in the proof, and its injectivity gives `FaithfulSMul R^nr K^nr`.
The theorem `exists_eq_div` in `StrictTargetTraitStructure` expresses every element of
`K^nr` as a quotient of elements of `R^nr`. Thus `IsFractionRing.of_field` identifies
`K^nr` as the localization of `R^nr` at its nonzero divisors.
`Algebra.WeaklyEtale.of_isLocalization` gives weak étaleness of the algebra, and
`AlgebraicGeometry.weaklyEtale_SpecMap_algebraMap` gives weak étaleness of its spectrum map.

For the second morphism, the proof uses the tower `endField k ⊆ K^nr ⊆ Ω_s`.
The definition of `Ω_s` as a separable closure inside an extension gives separability over
`endField k`. The private lemma for an intermediate field first applies
`Algebra.isSeparable_tower_top_of_isSeparable` to pass to separability over the intermediate
field. It then uses `Algebra.IndEtale.of_isSeparable`, which expresses a separable algebraic
extension as a filtered union of finite étale extensions. The ind-étale algebra is weakly
étale, and `AlgebraicGeometry.weaklyEtale_SpecMap_algebraMap` again gives the result for
the spectrum map. The implication from ind-étale to weakly étale is
Proposition 2.3.3(1) of Bhatt–Scholze, [*The pro-étale topology for schemes*](https://arxiv.org/abs/1309.1198v2).
