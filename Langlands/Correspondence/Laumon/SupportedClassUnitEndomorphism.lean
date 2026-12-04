import Langlands.Correspondence.Laumon.ConstantSupportedClass

/-!
# Endomorphisms of the support unit

An endomorphism of the support unit acts on a supported morphism by
precomposition. The action is transported by normalized ordinary pullback.
For a proper map of supports it passes through the proper unit class.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "C[" f "," g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "unit(" W ")" => (𝟙_ D[W])
local notation "ε" => Functor.Monoidal.εIso

section Units

variable {A B C : Over (Spec (.of k))}
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
  [LocallyOfFiniteType C.hom] [QuasiCompact C.hom] [IsSeparated C.hom]

/-- Pull back an endomorphism of the tensor unit using the monoidal unit comparison. -/
def upperStarUnitEnd (f : A ⟶ B) (s : unit(B) ⟶ unit(B)) : unit(A) ⟶ unit(A) :=
  (ε L[f]).hom ≫ L[f].map s ≫ (ε L[f]).inv

set_option backward.isDefEq.respectTransparency false in
/-- Normalized pullback of a unit endomorphism respects composition. -/
theorem upperStarUnitEnd_comp (f : A ⟶ B) (g : B ⟶ C) (s : unit(C) ⟶ unit(C)) :
    upperStarUnitEnd ℓ f (upperStarUnitEnd ℓ g s) = upperStarUnitEnd ℓ (f ≫ g) s := by
  have hu := boundedConstructibleUpperStarComp_hom_app_unit ℓ f g
  have hunit : (ε L[f ≫ g]).hom ≫ C[f,g].hom.app unit(C) =
      (ε L[f]).hom ≫ L[f].map (ε L[g]).hom := by
    rw [← cancel_mono (L[f].map (ε L[g]).inv ≫ (ε L[f]).inv)]
    simp only [Category.assoc, hu, Iso.hom_inv_id, ← L[f].map_comp_assoc,
      L[f].map_id, Category.id_comp]
  have hn := C[f,g].hom.naturality s
  simp only [Functor.comp_map] at hn
  simp only [upperStarUnitEnd, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hunit, ← reassoc_of% hn, hu]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem upperStarUnitEnd_id (s : unit(A) ⟶ unit(A)) : upperStarUnitEnd ℓ (𝟙 A) s = s := by
  have h := (boundedConstructibleUpperStarId Λ ℓ A).hom.naturality s
  simp only [Functor.id_map, boundedConstructibleUpperStarId_hom_app_unit] at h
  rw [upperStarUnitEnd, h, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The proper unit is natural for normalized endomorphisms of the tensor unit. -/
theorem comp_properUnitClass_eq (r : A ⟶ B) [IsProper r.left] (s : unit(B) ⟶ unit(B)) :
    s ≫ properUnitClass ℓ r = properUnitClass ℓ r ≫ R[r].map (upperStarUnitEnd ℓ r s) := by
  have h := (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ r).unit_naturality s
  simp only [properUnitClass_eq_unit_comp_map, upperStarUnitEnd, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h, ← R[r].map_comp_assoc (ε L[r]).inv, Iso.inv_hom_id,
    R[r].map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The unit endomorphism acting on a supported class passes through a proper map of supports. -/
theorem map_comp_properSupportComparison (r : A ⟶ B) (f : B ⟶ C) [IsProper r.left]
    (s : unit(B) ⟶ unit(B)) :
    R[f].map s ≫ properSupportComparison ℓ r f =
      properSupportComparison ℓ r f ≫ R[r ≫ f].map (upperStarUnitEnd ℓ r s) := by
  have hn := (boundedConstructibleLowerShriekComp_padicAlgCl ℓ r f).inv.naturality
    (upperStarUnitEnd ℓ r s)
  simp only [Functor.comp_map] at hn
  simp only [properSupportComparison]
  rw [← R[f].map_comp_assoc, comp_properUnitClass_eq, R[f].map_comp, Category.assoc, hn,
    Category.assoc]

end Units

section Classes

variable {A B X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {a : A ⟶ X} {b : B ⟶ Y} {r : A ⟶ B} {g : X ⟶ Y}

set_option backward.isDefEq.respectTransparency false in
private lemma map_unit_end_comp_lowerShriekUnitBaseChangeIso (sq : IsPullback r a b g)
    (s : unit(B) ⟶ unit(B)) :
    L[g].map (R[b].map s) ≫ (lowerShriekUnitBaseChangeIso ℓ sq).hom =
      (lowerShriekUnitBaseChangeIso ℓ sq).hom ≫ R[a].map (upperStarUnitEnd ℓ r s) := by
  have h := (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).naturality s
  simp only [Functor.comp_map] at h
  simp only [lowerShriekUnitBaseChangeIso_hom, Category.assoc, reassoc_of% h,
    ← R[a].map_comp, upperStarUnitEnd, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback carries the action of a unit endomorphism to the action of its normalized
pullback on the new support. -/
theorem supportedClassPullback_precomp_map (sq : IsPullback r a b g)
    {M : D[Y]} (s : unit(B) ⟶ unit(B)) (z : R[b].obj unit(B) ⟶ M) :
    supportedClassPullback ℓ sq (R[b].map s ≫ z) =
      R[a].map (upperStarUnitEnd ℓ r s) ≫ supportedClassPullback ℓ sq z := by
  rw [← cancel_epi (lowerShriekUnitBaseChangeIso ℓ sq).hom]
  simp only [supportedClassPullback_apply, Iso.hom_inv_id_assoc, Functor.map_comp]
  rw [← Category.assoc (lowerShriekUnitBaseChangeIso ℓ sq).hom,
    ← map_unit_end_comp_lowerShriekUnitBaseChangeIso, Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the unit action also holds with the coefficient expressed on the field. -/
theorem supportedClassPullbackFromPoint_precomp_map (sq : IsPullback r a b g)
    (T : D[(point k)]) (s : unit(B) ⟶ unit(B)) (z : R[b].obj unit(B) ⟶ L[toPoint Y].obj T) :
    supportedClassPullbackFromPoint ℓ T sq (R[b].map s ≫ z) =
      R[a].map (upperStarUnitEnd ℓ r s) ≫ supportedClassPullbackFromPoint ℓ T sq z := by
  simp only [supportedClassPullbackFromPoint_apply, supportedClassPullback_precomp_map, Category.assoc]

end Classes

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.upperStarUnitEnd_comp
#print axioms AlgebraicGeometry.ProEtale.CondensedRing.map_comp_properSupportComparison
#print axioms AlgebraicGeometry.ProEtale.CondensedRing.supportedClassPullbackFromPoint_precomp_map
