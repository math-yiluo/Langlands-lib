import Langlands.Correspondence.Laumon.ArithmeticAffineLineCohomology
import WeilConjectures.AlgebraicGeometry.AffineSpace.FiniteFieldArtinSchreierMap
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierChartAction
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorDescent
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorFacts
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierScalars
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Line
import WeilConjectures.CategoryTheory.Monoidal.EndTensorUnit
import WeilConjectures.CategoryTheory.Monoidal.TensorInverse
import WeilConjectures.ConstructibleSheaf.ProEtaleModule.RetractPadicAlgCl
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperLowerShriek
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleAdditive
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ShriekCompositionPadicAlgCl
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Finite

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Projectors

variable {C K H : Type*} [Category C] [Preadditive C] [CommRing K] [Linear K C]
  [AddCommGroup H] [Fintype H] [Invertible (Fintype.card H : K)]
  {P : C} (τ : H → (P ⟶ P)) (hτ : ∀ a b, τ a ≫ τ b = τ (a + b))

private abbrev characterAverage (χ : AddChar H K) : P ⟶ P :=
  ∑ a : H, (⅟(Fintype.card H : K) * χ (-a)) • τ a

include hτ in
private theorem characterAverage_comp (χ χ' : AddChar H K) :
    characterAverage τ χ ≫ characterAverage τ χ' =
      (⅟(Fintype.card H : K) * ∑ a : H, χ' (-a) * χ a) • characterAverage τ χ := by
  have he (b : H) : characterAverage τ χ ≫ τ b = χ b • characterAverage τ χ := by
    simp only [characterAverage, Preadditive.sum_comp, Linear.smul_comp, hτ,
      Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun a ↦ ?_
    simp only [Equiv.coe_addRight, neg_add_rev]
    congr 1
    have h : χ b * χ (-b) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [AddChar.map_add_eq_mul]
    linear_combination (-(⅟(Fintype.card H : K) * χ (-a))) * h
  change characterAverage τ χ ≫ (∑ a : H, (⅟(Fintype.card H : K) * χ' (-a)) • τ a) = _
  simp only [Preadditive.comp_sum, Linear.comp_smul, he, smul_smul, mul_assoc,
    Finset.mul_sum, Finset.sum_smul]

omit [Preadditive C] [Linear K C] in
private theorem characterAverage_selfScalar (χ : AddChar H K) :
    (⅟(Fintype.card H : K) * ∑ a : H, χ (-a) * χ a) = 1 := by
  have h (a : H) : χ (-a) * χ a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, invOf_mul_self]

include hτ in
private theorem characterAverage_idempotent (χ : AddChar H K) :
    characterAverage τ χ ≫ characterAverage τ χ = characterAverage τ χ := by
  rw [characterAverage_comp τ hτ, characterAverage_selfScalar χ, one_smul]

include hτ in
private theorem characterAverage_one_comp (χ : AddChar H K) (hχ : ∑ a : H, χ (-a) = 0) :
    characterAverage τ (1 : AddChar H K) ≫ characterAverage τ χ = 0 := by
  rw [characterAverage_comp τ hτ]
  simp only [AddChar.one_apply, mul_one, hχ, mul_zero, zero_smul]

end Projectors

section ImageProjectors

variable {C : Type*} [Category C] [Abelian C] {P : C}

private theorem image_ι_comp_factorThruImage_of_idempotent {p : P ⟶ P}
    (hp : p ≫ p = p) : image.ι p ≫ factorThruImage p = 𝟙 (image p) := by
  rw [← cancel_epi (factorThruImage p), ← cancel_mono (image.ι p)]
  simpa only [Category.assoc, Category.id_comp, Category.comp_id, image.fac,
    image.fac_assoc] using hp

private theorem image_ι_comp_factorThruImage_eq_zero {p q : P ⟶ P}
    (hpq : p ≫ q = 0) : image.ι p ≫ factorThruImage q = 0 := by
  rw [← cancel_epi (factorThruImage p), ← cancel_mono (image.ι q)]
  simpa only [Category.assoc, zero_comp, comp_zero, image.fac, image.fac_assoc] using hpq

end ImageProjectors

section UnitCancellation

variable {C : Type*} [Category C] [MonoidalCategory C]

private theorem isIso_of_retraction_and_unit_iso {T X Y : C} (eT : TensorInverse T)
    (eX : T ⊗ X ≅ 𝟙_ C) (eY : X ≅ Y) {s : X ⟶ Y} {r : Y ⟶ X}
    (hsr : s ≫ r = 𝟙 X) : IsIso s := by
  let F := tensorLeft T
  let eY' := (F.mapIso eY).symm ≪≫ eX
  let s' : 𝟙_ C ⟶ 𝟙_ C := eX.inv ≫ F.map s ≫ eY'.hom
  let r' : 𝟙_ C ⟶ 𝟙_ C := eY'.inv ≫ F.map r ≫ eX.hom
  have h : s' ≫ r' = 𝟙 _ := by
    simp [s', r', ← F.map_comp_assoc, hsr]
  have h' : r ≫ s = 𝟙 Y := by
    apply eT.fullyFaithfulTensorLeft.map_injective
    change F.map (r ≫ s) = F.map (𝟙 Y)
    rw [F.map_comp, F.map_id, ← cancel_mono eY'.hom, ← cancel_epi eY'.inv]
    have hh := (tensorUnit_endo_comm r' s').trans h
    simpa [r', s'] using hh
  exact ⟨r, hsr, h'⟩

private theorem isZero_obj_of_orthogonal_retracts {B : Type*} [Category B]
    [Preadditive B] [Preadditive C] (F : B ⥤ C) [F.Additive] {T : C} {X Y L : B}
    (eT : TensorInverse T) (eX : T ⊗ F.obj X ≅ 𝟙_ C) (eY : F.obj X ≅ F.obj Y)
    (s : Retract X Y) (r : Retract L Y) (hsr : s.i ≫ r.r = 0) :
    IsZero (F.obj L) := by
  have := isIso_of_retraction_and_unit_iso eT eX eY (s.map F).retract
  have hz : (s.map F).i ≫ (r.map F).r = 0 := by
    change F.map s.i ≫ F.map r.r = 0
    rw [← F.map_comp, hsr, F.map_zero]
  have hr : (r.map F).r = 0 := (cancel_epi (s.map F).i).mp (by simpa only [comp_zero] using hz)
  rw [IsZero.iff_id_eq_zero, ← (r.map F).retract, hr, comp_zero]

end UnitCancellation

section ArtinSchreierProjectors

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (k : Type u) [Field k] [Fintype k]

local notation "A" => AffineSpace PUnit (Spec (CommRingCat.of k))
local notation "q" => AffineSpace.artinSchreierMap PUnit (Spec (CommRingCat.of k)) (Fintype.card k)
local notation "F" => CondensedRing.upperStar Λ q
local notation "G" => CondensedRing.lowerStar Λ q
local notation "e" => condensedArtinSchreierProjector Λ k
local notation "τ" => condensedArtinSchreierTranslationAction Λ k
local notation "ρ" => condensedArtinSchreierChartProjection Λ k

private theorem artinSchreierTranslation_comp (a b : k) :
    (τ a).asHom ≫ (τ b).asHom = (τ (a + b)).asHom := by
  let := condensedArtinSchreierPullback_reflectsIsomorphisms Λ k
  let := Functor.faithful_of_preservesEqualizers_of_reflectsIsomorphisms F
  have := condensedArtinSchreierChart_isIso Λ k
  apply Functor.map_injective F
  apply (cancel_mono (Pi.lift (fun j : Fin (Fintype.card k) ↦
    ρ ((Fintype.equivFin k).symm j)))).1
  apply Pi.hom_ext
  intro c
  simp only [Category.assoc, Pi.lift_comp_π]
  rw [Functor.map_comp, Category.assoc, condensedArtinSchreierChart_translation,
    condensedArtinSchreierChart_translation, condensedArtinSchreierChart_translation,
    add_assoc, add_comm b a]

variable [Invertible (Fintype.card k : MonObj.Γ Λ)]

set_option maxHeartbeats 600000 in
private theorem artinSchreierProjector_idempotent (χ : AddChar k (MonObj.Γ Λ)) :
    (e χ).asHom ≫ (e χ).asHom = (e χ).asHom := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint A) (R := Λ))
  simpa only [condensedArtinSchreierProjector_eq_sum, End.sum_asHom, End.smul_asHom] using
    characterAverage_idempotent (fun a ↦ (τ a).asHom) (artinSchreierTranslation_comp Λ k) χ

set_option maxHeartbeats 600000 in
private theorem artinSchreierProjector_one_comp (χ : AddChar k (MonObj.Γ Λ))
    (hχ : ∑ a : k, χ (-a) = 0) : (e 1).asHom ≫ (e χ).asHom = 0 := by
  let := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint A) (R := Λ))
  simpa only [condensedArtinSchreierProjector_eq_sum, End.sum_asHom, End.smul_asHom] using
    characterAverage_one_comp (fun a ↦ (τ a).asHom) (artinSchreierTranslation_comp Λ k) χ hχ

set_option maxHeartbeats 400000 in
/-- The Artin–Schreier sheaf for the affine coordinate is the character summand of the cover. -/
def artinSchreierCoordIso (χ : AddChar k (MonObj.Γ Λ)) :
    condensedArtinSchreierSheafOf Λ k A χ (AffineSpace.coord (Spec (.of k)) PUnit.unit) ≅
      condensedArtinSchreierSheaf Λ k χ := by
  unfold condensedArtinSchreierSheafOf
  rw [ProjectiveLine.homOfVector_over_coord]
  exact (CondensedRing.upperStarId Λ A).app _

set_option maxHeartbeats 600000 in
private theorem nonempty_iso_regular_artinSchreierOne :
    Nonempty (Mod.regular (condensedRingObj Λ A) ≅ condensedArtinSchreierSheaf Λ k 1) := by
  let : CommRing (MonObj.Γ Λ) := inferInstance
  obtain ⟨_, _, ⟨em⟩, ⟨ei⟩, _⟩ := condensedArtinSchreier_properties_of_projectors Λ k
    (condensedArtinSchreierProjector_evaluation Λ k)
    (fun χ χ' ↦ (condensedArtinSchreierProjector_products Λ k χ χ').1)
    (condensedArtinSchreierProjector_products Λ k 1 1).2
    A 1 1 (AffineSpace.coord (Spec (.of k)) PUnit.unit)
  have hm : (1 : AddChar k (MonObj.Γ Λ)) * 1 = 1 := by
    ext a
    simp only [AddChar.one_apply, mul_one]
  have hi : (1 : AddChar k (MonObj.Γ Λ))⁻¹ = 1 := by rfl
  rw [hm] at em
  rw [hi] at ei
  exact ⟨ei.symm ≪≫ em ≪≫ artinSchreierCoordIso Λ k 1⟩

end ArtinSchreierProjectors

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev condensedScalars (l : ℕ) [Fact l.Prime] :=
  MonObj.Γ (Profinite.padicAlgClRingObj.{u} l)

private theorem isUnit_card_condensed : IsUnit (Fintype.card k : condensedScalars.{u} ℓ) := by
  have h : IsUnit (Fintype.card k : PadicAlgCl ℓ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [map_natCast] using h.map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)

private theorem sum_characterMap_eq_zero {R S : Type*} [Field R] [Semiring S]
    (c : R →+* S) (ψ : AddChar k R) (hψ : ψ ≠ 1) : ∑ a : k, c (ψ (-a)) = 0 := by
  have hsum : ∑ a : k, ψ (-a) = 0 :=
    (Fintype.sum_equiv (Equiv.neg k) _ _ fun _ ↦ rfl).trans (AddChar.sum_eq_zero_of_ne_one hψ)
  rw [← map_sum c, hsum, map_zero]

private theorem sum_condensedFourierCharacter_eq_zero (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    ∑ a : k, condensedFourierCharacter k ℓ ψ (-a) = 0 :=
  sum_characterMap_eq_zero k (Profinite.PadicAlgCl.constRingHom.{u} ℓ) ψ hψ

section CompactCohomology

variable [Fact (ringChar k ≠ ℓ)]

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l
local notation "A" => affineLine k
local notation "q" => AffineSpace.artinSchreierMap PUnit (Spec (CommRingCat.of k)) (Fintype.card k)
local notation "M" => Mod (Sheaf (Scheme.ProEt.topology A) Ab) (condensedRingObj 𝐐[ℓ] A)
local notation "S" => DerivedCategory.singleFunctor M 0

private def artinSchreierEndomorphism : fourierLine k ⟶ fourierLine k :=
  Over.homMk q (AffineSpace.artinSchreierMap_over PUnit (Spec (.of k)) (Fintype.card k))

private instance artinSchreierEndomorphism_isFinite : IsFinite (artinSchreierEndomorphism k).left :=
  (AffineSpace.finiteField_artinSchreier_map k).1

private instance artinSchreierEndomorphism_isProper : IsProper (artinSchreierEndomorphism k).left :=
  inferInstance

private def derivedArtinSchreierPushforwardIso :
    ((boundedConstructibleLowerStar ℓ (artinSchreierEndomorphism k)).obj (𝟙_ _)).obj ≅
      (S).obj (condensedArtinSchreierPushforward 𝐐[ℓ] k) := by
  let a := artinSchreierEndomorphism k
  let G := CondensedRing.lowerStar 𝐐[ℓ] q
  have : IsFinite q := artinSchreierEndomorphism_isFinite k
  have : AlgebraicGeometry.Etale q := (AffineSpace.finiteField_artinSchreier_map k).2.1
  let := preservesFiniteColimits_lowerStar_of_isFinite 𝐐[ℓ] q
  let e : (S).obj (𝟙_ M) ≅ 𝟙_ (DerivedCategory M) := DerivedCategory.singleFunctorObjUnitIso M
  exact (boundedConstructibleLowerStarCompatibility ℓ a).app _ ≪≫
    G.rightDerivedFunctor.mapIso e.symm ≪≫
    (G.rightDerivedFunctorIsoMapDerivedCategory.app _) ≪≫
    (G.mapDerivedCategorySingleFunctor 0).app _

local notation "D" => Dᵇc(Over.left (fourierLine k))⟦𝐐[ℓ]⟧
local notation "P" => condensedArtinSchreierPushforward 𝐐[ℓ] k
local notation "L" => condensedArtinSchreierSheaf 𝐐[ℓ] k
local notation "e" => condensedArtinSchreierProjector 𝐐[ℓ] k
local notation "χ₀" => condensedFourierCharacter k ℓ

private def artinSchreierRetract (χ : AddChar k (condensedScalars.{u} ℓ)) :
    Retract (L χ) P :=
  letI := (isUnit_card_condensed k ℓ).invertible
  { i := image.ι (e χ).asHom
    r := factorThruImage (e χ).asHom
    retract := image_ι_comp_factorThruImage_of_idempotent
      (artinSchreierProjector_idempotent 𝐐[ℓ] k χ) }

private def boundedConstructibleArtinSchreierPushforward : D :=
  let K := (boundedConstructibleLowerStar ℓ (artinSchreierEndomorphism k)).obj (𝟙_ D)
  ⟨(S).obj P, (boundedConstructible _).prop_of_iso (derivedArtinSchreierPushforwardIso k ℓ) K.property⟩

/-- The degree-zero Artin–Schreier character summand on the affine line over `k`. -/
def boundedConstructibleArithmeticArtinSchreierLine
    (χ : AddChar k (condensedScalars.{u} ℓ)) : D := by
  let K := boundedConstructibleArtinSchreierPushforward k ℓ
  let : IsNoetherian A := isNoetherian_of_locallyOfFiniteType (A ↘ Spec (.of k))
  exact ⟨(S).obj (L χ), boundedConstructible_of_retract_padicAlgClRingObj ℓ
    ((artinSchreierRetract k ℓ χ).map S) K.property⟩

local notation "B" => boundedConstructibleArithmeticArtinSchreierLine k ℓ
local notation "K" => boundedConstructibleArtinSchreierPushforward k ℓ

private def boundedConstructibleArtinSchreierRetract (χ : AddChar k (condensedScalars.{u} ℓ)) :
    Retract (B χ) K := by
  let r := (artinSchreierRetract k ℓ χ).map S
  let I := ObjectProperty.fullyFaithfulι (boundedConstructible (condensedRingObj 𝐐[ℓ] A))
  refine ⟨I.preimage r.i, I.preimage r.r, ?_⟩
  apply I.map_injective
  change r.i ≫ r.r = 𝟙 _
  exact r.retract

private theorem boundedConstructibleArtinSchreierRetract_orthogonal
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    (boundedConstructibleArtinSchreierRetract k ℓ 1).i ≫
      (boundedConstructibleArtinSchreierRetract k ℓ (χ₀ ψ)).r = 0 := by
  let := (isUnit_card_condensed k ℓ).invertible
  apply ObjectProperty.hom_ext
  change (S).map (image.ι (e 1).asHom) ≫ (S).map (factorThruImage (e (χ₀ ψ)).asHom) = 0
  rw [← (S).map_comp, image_ι_comp_factorThruImage_eq_zero
    (artinSchreierProjector_one_comp 𝐐[ℓ] k (χ₀ ψ) (sum_condensedFourierCharacter_eq_zero k ℓ ψ hψ)),
    (S).map_zero]

private def artinSchreierCompactPushforwardIso :
    (boundedConstructibleLowerShriek ℓ (fourierLineStructure k)).obj (𝟙_ D) ≅
      (boundedConstructibleLowerShriek ℓ (fourierLineStructure k)).obj K := by
  let a := artinSchreierEndomorphism k
  let p := fourierLineStructure k
  let F := boundedConstructibleLowerShriek ℓ p
  have h : a ≫ p = p := Over.OverMorphism.ext
    (AffineSpace.artinSchreierMap_over PUnit (Spec (.of k)) (Fintype.card k))
  let e₀ := eqToIso (congrArg (boundedConstructibleLowerShriek ℓ) h.symm)
  let e₁ := boundedConstructibleLowerShriekComp_padicAlgCl ℓ a p
  let e₂ := boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ a
  let e₃ : (boundedConstructibleLowerStar ℓ a).obj (𝟙_ D) ≅ K :=
    (ObjectProperty.fullyFaithfulι (boundedConstructible (condensedRingObj 𝐐[ℓ] A))).preimageIso
      (derivedArtinSchreierPushforwardIso k ℓ)
  exact e₀.app (𝟙_ D) ≪≫ e₁.app (𝟙_ D) ≪≫ F.mapIso (e₂.app (𝟙_ D) ≪≫ e₃)

set_option maxHeartbeats 600000 in
/-- The nontrivial Artin–Schreier line on the arithmetic affine line has zero compact cohomology. -/
theorem isZero_arithmeticArtinSchreierCompactCohomology
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    IsZero ((boundedConstructibleLowerShriek ℓ (fourierLineStructure k)).obj (B (χ₀ ψ))) := by
  let := (isUnit_card_condensed k ℓ).invertible
  let F := boundedConstructibleLowerShriek ℓ (fourierLineStructure k)
  let T := boundedConstructibleTateTwist ℓ (fourierBase k) 1 2
  let T' := boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-2)
  let ε := boundedConstructibleTateTwistOneTensorNegIso k ℓ (fourierBase k) 2
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  let := boundedConstructibleBraiding (ℓ := ℓ) (X := fourierBase k)
  let eT : TensorInverse T := ⟨T', ε, β_ T' T ≪≫ ε⟩
  obtain ⟨e₁⟩ := nonempty_iso_regular_artinSchreierOne 𝐐[ℓ] k
  let e₂ : (S).obj (𝟙_ M) ≅ 𝟙_ (DerivedCategory M) := DerivedCategory.singleFunctorObjUnitIso M
  let e₃ : B 1 ≅ 𝟙_ D :=
    (ObjectProperty.fullyFaithfulι _).preimageIso ((S).mapIso e₁.symm ≪≫ e₂)
  exact isZero_obj_of_orthogonal_retracts F eT
    ((tensorLeft T).mapIso (F.mapIso e₃ ≪≫ arithmeticAffineLineLowerShriekUnitIso k ℓ) ≪≫ ε)
    (F.mapIso e₃ ≪≫ artinSchreierCompactPushforwardIso k ℓ)
    (boundedConstructibleArtinSchreierRetract k ℓ 1)
    (boundedConstructibleArtinSchreierRetract k ℓ (χ₀ ψ))
    (boundedConstructibleArtinSchreierRetract_orthogonal k ℓ ψ hψ)

end CompactCohomology

end Langlands.Henniart.Laumon
