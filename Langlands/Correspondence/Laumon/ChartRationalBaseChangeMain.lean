import Langlands.Correspondence.Laumon.ChartRationalBaseChange
import Langlands.Tactic.ApplySyntactic

/-!
# Rational base change of vanishing cycles from the specialization cones

For a chart `f : X ⟶ Spec (endRing k)`, the systems of vanishing cycles whose maps and actions are
transported from the specialization cones satisfy the rational base change property
`IsChartRationalBaseChange` along any change of the end trait with the same strict target.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section RationalBaseChange

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] (r : endRing k →+* A₁)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = endStrictRingHom k)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  {I : Type*} [Category I]
  (B : I ⥤ DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  (B₁ : I ⥤ DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
    (condensedRingObj Λ (chartBaseChange r f))))
  (κ : B ⋙ L((chartBaseChangeProjection r f)^*⟦Λ⟧) ≅ B₁)
  (S₀ : VanishingCyclesMaps (endStrictRingHom k) f)
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))

include κ in
set_option maxHeartbeats 2000000 in
set_option linter.unusedSectionVars false in
/-- Rational base change for a system `S₀` on the original chart whose maps and actions are
transported from the specialization cones, given a natural isomorphism `κ` from the pullback of
`B` to the changed chart to `B₁`: the system `S₁` of `exists_isSystem_chartCone` on the changed
chart and the base changes `chartBaseChangeExchange` of the vanishing-cycles triangles witness
`IsChartRationalBaseChange`. -/
theorem isChartRationalBaseChange_of_chartCone
    (hS₀ : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))} (g : K ⟶ K'),
      S₀.map Λ g = (chartSpecializationCone Λ (ι := endStrictRingHom k) f hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f) g)
    (hA₀ : ∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X)))
      (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      S₀.act Λ B σ hσ = (chartSpecializationCone Λ (ι := endStrictRingHom k) f hW).transportHom
        (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
        (chartSpecializationCone Λ (ι := endStrictRingHom k) f hW)
        (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) (chartActTriangle Λ f hW B σ hσ).hom₃) :
    IsChartRationalBaseChange r ι₁ h f Λ B B₁ S₀ x₀ hx₀ := by
  obtain ⟨S₁, hS₁, hM₁, hA₁⟩ := exists_isSystem_chartCone ι₁ (chartBaseChangeMap r f) hW
  unfold IsChartRationalBaseChange
  refine ⟨κ, S₁, hS₁, ?t, ?_, fun x₁ hx => ⟨?_, ?_, ?_⟩⟩
  case t =>
    intro i
    apply_syntactic @chartBaseChangeExchange
    exact hW
  · intro i
    apply_syntactic @isChartBaseChangeExchange_chartBaseChangeExchange
  · intro i
    apply_syntactic isIso_chartRationalBaseChange r ι₁ h f Λ hW B B₁ κ S₁
      (fun i => chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i)) x₀ hx₀
      x₁ hx (hM₁ Λ) (fun i => isChartBaseChangeExchange_chartBaseChangeExchange r f
        (endStrictRingHom k) ι₁ h Λ hW (B.obj i)) i
  · intro i j g
    apply_syntactic chartRationalBaseChange_naturality r ι₁ h f Λ hW B B₁ κ S₀ S₁ x₀ hx₀
      x₁ hx hS₀ (hM₁ Λ) g
  · intro i σ h₁ hx₁
    apply_syntactic chartRationalBaseChange_galois r ι₁ h f Λ hW B B₁ κ S₀ S₁ x₀ hx₀
      x₁ hx hA₀ (hA₁ Λ) hS₁.2.1 i σ h₁ hx₁

end RationalBaseChange

end Langlands.Henniart.Laumon
