import Langlands.Correspondence.Laumon.ChartSpecializationRestriction

/-!
# Open restriction of strict-chart specialization

The universal property compares two Cartesian presentations of constant families. Open
exchange then compares specialization of the two pullbacks of a complex.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section ConstantFamily

/-- A map of schemes over a common base induces a Cartesian square between supplied
presentations of their constant families. -/
theorem exists_constantFamily_map {S B Y₁ Y₂ X₁ X₂ : Scheme.{u}}
    {b : S ⟶ B} {p₁ : Y₁ ⟶ B} {p₂ : Y₂ ⟶ B} {g₁ : X₁ ⟶ Y₁} {g₂ : X₂ ⟶ Y₂}
    {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S}
    (h₁ : IsPullback g₁ f₁ p₁ b) (h₂ : IsPullback g₂ f₂ p₂ b) (j : Y₁ ⟶ Y₂)
    (hj : j ≫ p₂ = p₁) :
    ∃ v : X₁ ⟶ X₂, v ≫ f₂ = f₁ ∧ IsPullback v g₁ g₂ j := by
  have hw : (g₁ ≫ j) ≫ p₂ = f₁ ≫ b := by rw [Category.assoc, hj, h₁.w]
  obtain ⟨v, hvg, hvf⟩ : ∃ v : X₁ ⟶ X₂, v ≫ g₂ = g₁ ≫ j ∧ v ≫ f₂ = f₁ :=
    ⟨h₂.lift _ _ hw, h₂.lift_fst _ _ _, h₂.lift_snd _ _ _⟩
  refine ⟨v, hvf, IsPullback.of_right ?_ hvg h₂.flip⟩
  rw [hvf, hj]
  exact h₁.flip

variable {κ : Type u} [Field κ] (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ] {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ)
  {X₁ X₂ Y₁ Y₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (v : X₁ ⟶ X₂) (hv : v ≫ f₂ = f₁) [IsOpenImmersion v]
  {p₁ : strictChart ι f₁ ⟶ Y₁} {p₂ : strictChart ι f₂ ⟶ Y₂} {j : Y₁ ⟶ Y₂}
  (hp : strictChartMap ι v hv ≫ p₂ = p₁ ≫ j)

include hp in
set_option backward.isDefEq.respectTransparency false in
/-- Open exchange applied to a pullback complex, with the two successive pullbacks compared
around the square relating the charts and the source schemes. -/
theorem isIso_map_chartSpecialization_pullback_iff
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y₂) Ab.{u + 1})
      (condensedRingObj Λ Y₂))) :
    IsIso (L((strictChartSpecialMap ι v hv)^*⟦Λ⟧).map
      (chartSpecialization Λ f₂ (L((p₂)^*⟦Λ⟧).obj K))) ↔
      IsIso (chartSpecialization Λ f₁ (L((p₁)^*⟦Λ⟧).obj (L((j)^*⟦Λ⟧).obj K))) := by
  let e := ((leftDerivedUpperStarCompOfEq Λ hp).symm ≪≫
    leftDerivedUpperStarComp Λ p₁ j).app K
  exact (isIso_map_chartSpecialization_iff Λ (ι := ι) v hv _).trans
    (isIso_chartSpecialization_iff_of_iso Λ f₁ e)

end ConstantFamily

end Langlands.Henniart.Laumon
