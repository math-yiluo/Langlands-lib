# Uniqueness of the arithmetic action at points with zero special stalk

The module `Langlands.Correspondence.Laumon.VanishingCyclesActionUniqueness` shows that two
arithmetic actions on the vanishing cycles `Φ(B)` of a chart, each compatible with the
vanishing-cycles triangle (`IsVanishingCyclesAction`, module
`Langlands.Correspondence.Laumon.NearbyCycleContinuity`), induce the same action on the stalk
complex at the lift of a rational point at which the stalk of the special restriction
`Li^* B^nr` vanishes.

This is what makes the action on the stalk at the closed pair independent of the chosen
compatible system in `LocalFourierConcentrationReductionProof`: on the local chart the special
stalk vanishes by `isZero_localFourierKernel_specialStalk` (module
`Langlands.Correspondence.Laumon.LocalFourierKernelSpecialStalk`), and on the global charts by
`isZero_localFourierGlobalKernel_specialStalk` (module
`Langlands.Correspondence.Laumon.LocalFourierConcentrationPhases`).

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`. Here `f : X ⟶ Spec A` is a
chart, `ι₀ : A →+* endStrictRing k`, and `s_σ` is the automorphism `strictChartSpecialGalois f σ hσ`
of the strict special fibre.

- `exists_hom₃_sub_eq_mor₃_comp`: two morphisms `θ₁ θ₂` from the pullback along `s_σ` of the
  vanishing-cycles triangle of `B^nr` to that triangle with the same second component satisfy
  `θ₁.hom₃ - θ₂.hom₃ = mor₃ ≫ g` for some `g`, where `mor₃ : L(s_σ)^* Φ(B) ⟶ L(s_σ)^* Li^* B^nr[1]`
  is the third morphism of the pulled-back triangle.
- `leftDerivedUpperStar_map_eq_of_isVanishingCyclesAction`: if `φ₁` and `φ₂` are compatible
  actions and the stalk at `x` of `L(s_σ)^* Li^* B^nr` is zero, then
  `Lx^*(φ₁ σ) = Lx^*(φ₂ σ)`.
- `pointStalkAction_congr`: `pointStalkAction` depends on the action
  maps only through their pullbacks along the point.
- `isZero_leftDerivedUpperStar_galois_of_isZero`: at the lift `rationalStrictChartPoint x₀ hx₀` of
  a rational point, the stalk of `L(s_σ)^* Y` vanishes when the stalk of `Y` does.
- `rationalPointStalkAction_eq_of_isVanishingCyclesAction`: two compatible actions have the same
  `rationalPointStalkAction` at the lift of `x₀` when the stalk there of `Li^* B^nr` vanishes.

## Proofs

**The difference of two actions.** The pullback of the vanishing-cycles triangle along `s_σ` is
distinguished (`map_distinguished`, `chosenCoconeTriangle_distinguished`). The difference
`θ₁.hom₃ - θ₂.hom₃` composed with the second morphism of the triangle is
`(θ₁.hom₂ - θ₂.hom₂) ≫ mor₂ = 0` by the commutation of the squares. By the exactness of
`Hom(-, Φ(B))` on the triangle (`Triangle.yoneda_exact₃`) the difference factors through `mor₃`.

**Pulling back to the point.** For a compatible action the third component of the morphism of
triangles is the action map (`IsVanishingCyclesAction`), and both actions have the second
component given by the nearby-cycles action. So `φ₁ σ - φ₂ σ = mor₃ ≫ g`. The target of `mor₃`
is `L(s_σ)^* Li^* B^nr[1]`; its stalk at `x` is the shift of the stalk of `L(s_σ)^* Li^* B^nr`
(`commShiftIso` of `Lx^*`), which vanishes. So `Lx^*(g) = 0` and `Lx^*(φ₁ σ) = Lx^*(φ₂ σ)`.

**The stalk action.** `pointStalkAction` is built from `Lx^*(act σ)` and maps that do not depend
on the action; `simp` with the equality of the pullbacks gives the equality.

**The Galois-translated stalk.** By `rationalStrictChartPoint_galois`,
`x ≫ s_σ = Spec(τ) ≫ x` for the residue automorphism `τ = strictResidueGalois σ`. The stalk of
`L(s_σ)^* Y` at `x` is therefore the pullback along `Spec(τ)` of the stalk of `Y` at `x`, through
the composition isomorphisms `leftDerivedUpperStarComp` and `leftDerivedUpperStarCompOfEq`, and it
vanishes with it.
