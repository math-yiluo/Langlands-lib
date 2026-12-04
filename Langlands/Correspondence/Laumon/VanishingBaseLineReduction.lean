import Langlands.Correspondence.Laumon.VanishingBaseLineUnramifiedTwist
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof

/-!
# Twists of vanishing cycles by lines from the base: the reductions

This module proves `VanishingBaseLineTensorReductionStatement` and
`LocalFourierBaseLineTensorReductionStatement` of
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`. From
`VanishingBaseLineSystemStatement` it obtains on each chart a compatible system of maps on the
vanishing cycles with a system of twists, adding the generic-fibre comparisons
(`exists_isSystem_baseLineSystem`); the unramified clauses are
`isChartUnramifiedTwist_of` of `Langlands.Correspondence.Laumon.VanishingBaseLineUnramifiedTwist`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Reduction

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- The coefficient compatibility of a system of maps does not involve its generic-fibre
comparisons. -/
theorem isCoefficientCompatible_withGeneric {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of (endRing k))} (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (g : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
      (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))),
      chartVanishingCycles Λ f K ⟶ algebraicChartVanishingCycles Λ f K) (h : S.IsCoefficientCompatible) :
    VanishingCyclesMaps.IsCoefficientCompatible { S with generic := g } :=
  h

/-- A system of twists of vanishing cycles for `S` is one for every system with the same maps,
action and coefficient comparisons: the generic-fibre comparisons do not enter. -/
theorem isVanishingBaseLineSystem_withGeneric {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of (endRing k))} (S : VanishingCyclesMaps (endStrictRingHom k) f)
    (g : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
      (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))),
      chartVanishingCycles Λ f K ⟶ algebraicChartVanishingCycles Λ f K)
    {θ : VanishingBaseLineTwistFamily f} (h : IsVanishingBaseLineSystem f S θ) :
    IsVanishingBaseLineSystem f { S with generic := g } θ :=
  h

/-- From `VanishingBaseLineSystemStatement`: on every chart over the end trait of a finite field
there is a compatible system of maps on the vanishing cycles (`VanishingCyclesMaps.IsSystem`)
with a system of twists. The generic-fibre comparisons are the third components of morphisms of
triangles over the identity and the generic-fibre comparison of nearby cycles
(`exists_chartVanishingTriangle_hom_algebraic`), and their compatibilities follow from
`VanishingCyclesMaps.isGenericCompatible_of` and `nearbyGenericFibreComparison_spec`; the maps,
the action and the coefficient comparisons, and hence the twists, are unchanged. -/
theorem exists_isSystem_baseLineSystem (hT : VanishingBaseLineSystemStatement.{u})
    (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k))) :
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) f, S.IsSystem ∧
      ∃ θ : VanishingBaseLineTwistFamily f, IsVanishingBaseLineSystem f S θ := by
  obtain ⟨S, hF, hE, hC, θ, hθ⟩ := hT k X f
  have hθg : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ (endStrictRingHom k) f K :=
    fun Λ _ _ K => exists_chartVanishingTriangle_hom_algebraic Λ K
      (((nearbyGenericFibreComparison_spec k).2 Λ (endRing k) (endStrictRingHom k) X f).2.2.1 K)
  let S' : VanishingCyclesMaps (endStrictRingHom k) f :=
    { S with generic := fun Λ _ _ K => (Classical.choose (hθg Λ K)).hom₃ }
  have hF' : S'.IsFunctorial := hF
  have hE' : S'.IsEquivariant := hE
  have hC' : S'.IsCoefficientCompatible :=
    isCoefficientCompatible_withGeneric S (fun Λ _ _ K => (Classical.choose (hθg Λ K)).hom₃) hC
  have hθ' : IsVanishingBaseLineSystem f S' θ :=
    isVanishingBaseLineSystem_withGeneric S (fun Λ _ _ K => (Classical.choose (hθg Λ K)).hom₃) hθ
  exact ⟨S', ⟨hF', hE', hC', VanishingCyclesMaps.isGenericCompatible_of
    nearbyGenericFibreComparison_spec S' hF' hE' hC'
    (fun Λ _ _ K => ⟨Classical.choose (hθg Λ K), (Classical.choose_spec (hθg Λ K)).1,
      (Classical.choose_spec (hθg Λ K)).2, rfl⟩)⟩, θ, hθ'⟩

/-- **Twists of vanishing cycles from their inputs**: `VanishingBaseLineSystemStatement` and
`UnramifiedStrictLineStatement` imply `VanishingBaseLineTensorStatement`. -/
theorem vanishingBaseLineTensorReduction : VanishingBaseLineTensorReductionStatement.{u} := by
  intro hT hU k _ _ X f
  obtain ⟨S, hS, θ, hθ⟩ := exists_isSystem_baseLineSystem hT k X f
  exact ⟨S, hS, θ, hθ, fun ℓ _ _ χ x₀ hx₀ =>
    isChartUnramifiedTwist_of ℓ f hU S hS.1 hS.2.1 θ hθ χ x₀ hx₀ _ _ _⟩

/-- **Twists of the local Fourier transforms from their inputs**:
`VanishingBaseLineSystemStatement`, `UnramifiedStrictLineStatement` and
`LocalFourierKernelBaseLineStatement` imply `LocalFourierBaseLineTensorStatement`. -/
theorem localFourierBaseLineTensorReduction : LocalFourierBaseLineTensorReductionStatement.{u} := by
  intro hT hU hK k _ _ ℓ _ _ ψ χ
  obtain ⟨S, hS, θ, hθ⟩ :=
    exists_isSystem_baseLineSystem hT k (localFourierProduct k) (localFourierChart k)
  refine ⟨⟨S, hS⟩, θ, hθ, fun φ => ?_⟩
  obtain ⟨κ⟩ := hK k ℓ ψ φ (unramifiedLineComplex ℓ χ)
  exact ⟨κ, isChartUnramifiedTwist_of ℓ (localFourierChart k) hU S hS.1 hS.2.1 θ hθ χ
    (localFourierClosedPoint k) (localFourierClosedPoint_chart k) _ _
    (fun V => κ.app (localFourierInput ℓ V))⟩

end Reduction

end Langlands.Henniart.Laumon
