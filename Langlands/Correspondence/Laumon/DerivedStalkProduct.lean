import Langlands.Correspondence.Laumon.StrictTargetTraitUnit
import WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The stalk product of the derived direct image of a supported complex

The universal property of a fan of restriction units gives the universal property of the
stalk restrictions of a derived direct image, through the two inverse-image adjunctions.
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Adjunction

variable {C D E : Type*} [Category C] [Category D] [Category E] {I : Type*}
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {Lᵢ : I → D ⥤ E} {Rᵢ : I → E ⥤ D}
  (adjᵢ : ∀ i, Lᵢ i ⊣ Rᵢ i) {F : C ⥤ E} (e : ∀ i, F ≅ L ⋙ Lᵢ i) (B : D)

private def counitFan : Fan (fun i ↦ (Lᵢ i).obj B) :=
  Fan.mk (F.obj (R.obj B)) fun i ↦ (e i).hom.app (R.obj B) ≫ (Lᵢ i).map (adj.counit.app B)

private def isLimit_counitFan [F.IsEquivalence]
    (hB : IsLimit (Fan.mk B fun i ↦ (adjᵢ i).unit.app B)) :
    IsLimit (counitFan adj e B) := by
  let Q := counitFan adj e B
  apply Fan.IsLimit.ofBijective
  intro W
  let H := F.objPreimage W
  apply Fan.bijective_of_iso Q (F.objObjPreimageIso W)
  let hprod := Equiv.ofBijective _ (Fan.IsLimit.bijective hB (L.obj H))
  let components := Equiv.piCongrRight fun i ↦
    ((adjᵢ i).homEquiv (L.obj H) ((Lᵢ i).obj B)).symm.trans
      (Iso.homCongr ((e i).symm.app H) (Iso.refl ((Lᵢ i).obj B)))
  let liftEquiv := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv (X := H) (Y := R.obj B)
  let q := liftEquiv.symm.trans (((adj.homEquiv H B).symm.trans hprod).trans components)
  have hq (m : H ⟶ R.obj B) (i : I) : q (F.map m) i = F.map m ≫ Q.proj i := by
    change (Iso.homCongr ((e i).symm.app H) (Iso.refl ((Lᵢ i).obj B)))
      (((adjᵢ i).homEquiv (L.obj H) ((Lᵢ i).obj B)).symm
        (((adj.homEquiv H B).symm (liftEquiv.symm (liftEquiv m))) ≫ (adjᵢ i).unit.app B)) = _
    rw [Equiv.symm_apply_apply, (adjᵢ i).homEquiv_naturality_left_symm,
      (adjᵢ i).homEquiv_symm_unit, Category.comp_id, adj.homEquiv_counit,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Functor.map_comp]
    change (e i).hom.app H ≫ (Lᵢ i).map (L.map m) ≫ (Lᵢ i).map (adj.counit.app B) =
      F.map m ≫ (e i).hom.app (R.obj B) ≫ (Lᵢ i).map (adj.counit.app B)
    exact ((e i).hom.naturality_assoc m _).symm
  have h : (fun (b : F.obj H ⟶ Q.pt) i ↦ b ≫ Q.proj i) = q := by
    funext b i
    obtain ⟨m, rfl⟩ := liftEquiv.surjective b
    exact (hq m i).symm
  rw [h]
  exact q.bijective

end Adjunction

local notation "𝒟[" Λ ", " X "]" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section Schemes

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y P : Scheme.{u}} (c : X ⟶ Y) (t : P ⟶ Y) {I : Type v} (x : I → (P ⟶ X))
  (hx : ∀ i, x i ≫ c = t) (B : 𝒟[Λ, X])

/-- The stalk restrictions from `Lt^* Rc_* B` to `L(x i)^* B`, obtained from the counit
of `Lc^* ⊣ Rc_*`. -/
def derivedPointStalkFan : Fan (fun i ↦ L((x i)^*⟦Λ⟧).obj B) :=
  Fan.mk (L((t)^*⟦Λ⟧).obj (R((c)_*⟦Λ⟧).obj B)) fun i ↦
    (leftDerivedUpperStarCompOfEq Λ (hx i)).hom.app _ ≫
      L((x i)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ c).counit.app B)

/-- If the closed restriction units form a limit fan, the stalk restrictions of the direct
image form a limit fan over the stalks, for `t` an isomorphism. -/
def isLimit_derivedPointStalkFan [IsIso t]
    (hB : IsLimit (Fan.mk B fun i ↦ (derivedUpperStarLowerStarAdjunction Λ (x i)).unit.app B)) :
    IsLimit (derivedPointStalkFan Λ c t x hx B) := by
  haveI : L((t)^*⟦Λ⟧).IsEquivalence :=
    (leftDerivedUpperStarEquivalenceOfIsIso Λ t).isEquivalence_functor
  exact isLimit_counitFan (derivedUpperStarLowerStarAdjunction Λ c)
    (fun i ↦ derivedUpperStarLowerStarAdjunction Λ (x i))
    (fun i ↦ leftDerivedUpperStarCompOfEq Λ (hx i)) B hB

end Schemes

/-- The stalk product of the direct image at a point isomorphic to the base follows from
the product of restriction units on the source. -/
def DerivedPointStalkProductStatement : Prop :=
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ],
  ∀ {X Y P : Scheme.{u}} (c : X ⟶ Y) (t : P ⟶ Y) [IsIso t]
    {I : Type v} (x : I → (P ⟶ X)) (hx : ∀ i, x i ≫ c = t) (B : 𝒟[Λ, X]),
    Nonempty (IsLimit (Fan.mk B fun i ↦ (derivedUpperStarLowerStarAdjunction Λ (x i)).unit.app B)) →
    Nonempty (IsLimit (derivedPointStalkFan Λ c t x hx B))

theorem derivedPointStalkProduct : DerivedPointStalkProductStatement := by
  intro Λ _ _ X Y P c t _ I x hx B hB
  obtain ⟨hB⟩ := hB
  exact ⟨isLimit_derivedPointStalkFan Λ c t x hx B hB⟩

end Langlands.Henniart.Laumon
