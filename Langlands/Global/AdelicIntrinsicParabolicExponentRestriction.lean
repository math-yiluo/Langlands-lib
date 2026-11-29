import Langlands.Global.AdelicNestedNormalizedPairing
import Langlands.Global.AdelicExponentPolynomialIntegral
import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.AdelicWeylParameterEquivalence
import Langlands.Global.CuspidalTestExpansion.PieceTranslates
import Langlands.GroupScheme.Rational.CentralSurjectionMaximalSplitTorusImageProof

/-! # Restriction of normalized exponents to a standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local notation "M" => fam.M Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "Pₗ" => (low).P L
local notation "e" => fam.intrinsicNestedLeviIso Q I hIQ

local instance : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I

omit [NumberField F] in
private theorem intrinsicParabolic_range_le :
    SubgroupFunctor.range ((low).p L ≫ j) ≤ SubgroupFunctor.range (fam.p I) := by
  intro X x hx
  obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hs : s ≫ ((low).p L).hom.hom ∈ (standardParabolic (fam.torus Q) fam.ν I.val).carrier X := by
    change _ ∈ (standardParabolic (low).i (low).ν (L).val).carrier X
    rw [← ((low).isCompatible L).parabolic_eq]
    exact ⟨s, rfl⟩
  rw [((fam.intrinsicStandardRootData Q).2.2.2 I.val hIQ).1] at hs
  rw [(fam.isCompatible I).parabolic_eq, Grp.comp_hom_hom, ← Category.assoc]
  exact hs

/-- The actual intrinsic parabolic in the outer Levi maps into the ambient inner parabolic. -/
def intrinsicNestedParabolicHom : Pₗ ⟶ fam.P I :=
  SubgroupFunctor.rangeFactor ((low).p L ≫ j) (fam.p I) (fam.intrinsicParabolic_range_le hIQ)

local notation "rP" => fam.intrinsicNestedParabolicHom hIQ

omit [NumberField F] in
@[reassoc]
theorem intrinsicNestedParabolicHom_comp : rP ≫ fam.p I = (low).p L ≫ j :=
  SubgroupFunctor.rangeFactor_comp _ _ _

omit [NumberField F] in
@[reassoc]
theorem intrinsicNestedParabolicHom_levi :
    (low).l L ≫ rP = (e).hom ≫ fam.l I := by
  apply cancel_mono_of_left (fam.p I)
  rw [Category.assoc, fam.intrinsicNestedParabolicHom_comp hIQ,
    Category.assoc, fam.intrinsicNestedLeviIso_hom_comp Q I hIQ, Category.assoc]

omit [NumberField F] in
private theorem intrinsicParabolic_characterRestrict_bijective :
    Function.Bijective (characterRestrict rP) := by
  have h₁ := ((low).isCompatible L).levi.characterRestrict_bijective
  have h₂ := (fam.isCompatible I).levi.characterRestrict_bijective
  have h₃ := CentralSurjectionImage.characterRestrict_bijective_of_iso e
  have hComp : (characterRestrict ((low).l L)).comp (characterRestrict rP) =
      (characterRestrict (e).hom).comp (characterRestrict (fam.l I)) := by
    rw [← characterRestrict_comp, ← characterRestrict_comp, fam.intrinsicNestedParabolicHom_levi hIQ]
  have h : Function.Bijective ((characterRestrict ((low).l L)).comp (characterRestrict rP)) :=
    hComp ▸ h₃.comp h₂
  refine ⟨fun _ _ hxy => h.1 (congrArg (characterRestrict ((low).l L)) hxy), ?_⟩
  intro χ
  obtain ⟨ψ, hψ⟩ := h.2 (characterRestrict ((low).l L) χ)
  exact ⟨ψ, h₁.1 hψ⟩

omit [NumberField F] in
private def intrinsicParabolicCharacterEquiv : rationalCharacters (fam.P I) ≃+ rationalCharacters Pₗ :=
  AddEquiv.ofBijective (characterRestrict rP) (fam.intrinsicParabolic_characterRestrict_bijective hIQ)

/-- Restriction along the intrinsic parabolic embedding is an equivalence on full complex
parameters because it factors on rational characters through the common inner Levi. -/
def intrinsicNestedParameterEquiv :
    ComplexCharacterParameter F (fam.P I) ≃ₗ[ℂ] ComplexCharacterParameter F Pₗ :=
  AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
    (fam.intrinsicParabolicCharacterEquiv hIQ).toIntLinearEquiv

omit [NumberField F] in
theorem intrinsicNestedParameterEquiv_toLinearMap :
    (fam.intrinsicNestedParameterEquiv hIQ).toLinearMap = parameterRestrict rP := by
  apply AlgebraTensorModule.ext
  intro z χ
  rfl

omit [NumberField F] in
/-- A full normalized exponent is unitary exactly when its restriction is unitary. -/
theorem intrinsicNestedParameterEquiv_realPart_zero_iff (lam : ComplexCharacterParameter F (fam.P I)) :
    parameterRealPart F Pₗ (fam.intrinsicNestedParameterEquiv hIQ lam) = 0 ↔
      parameterRealPart F (fam.P I) lam = 0 := by
  let r : RealCharacterParameter F (fam.P I) ≃ₗ[ℝ] RealCharacterParameter F Pₗ :=
    AlgebraTensorModule.congr (LinearEquiv.refl ℝ ℝ)
      (fam.intrinsicParabolicCharacterEquiv hIQ).toIntLinearEquiv
  have hr : r.toLinearMap = rationalCharacterRestrictReal rP := by
    apply AlgebraTensorModule.ext
    intro t χ
    rfl
  change parameterRealPart F Pₗ ((fam.intrinsicNestedParameterEquiv hIQ).toLinearMap lam) = 0 ↔ _
  rw [fam.intrinsicNestedParameterEquiv_toLinearMap hIQ, parameterRealPart_parameterRestrict, ← hr]
  change r (parameterRealPart F (fam.P I) lam) = 0 ↔ _
  exact ⟨fun h => r.injective (h.trans r.map_zero.symm), fun h => h ▸ r.map_zero⟩

/-- The intrinsic full positive split component maps into the ambient full positive component. -/
theorem intrinsicNestedParabolicHom_positive {a : AdelicGroupPoints F Pₗ}
    (ha : a ∈ (low).positiveSplitComponent L) :
    map F Pₗ (fam.P I) rP a ∈ fam.positiveSplitComponent I := by
  let : IsAffineHom (fam.M I).X.hom := (fam.isCompatible I).levi.isConnectedReductive.isAffineHom
  have hA := (fam.isCompatible I).splitComponent
  have hAl := ((low).isCompatible L).splitComponent
  obtain ⟨b, hb⟩ := hA.exists_factor hAl.1.1.1 (hAl.comp_iso e).1.2
  obtain ⟨t, ht, rfl⟩ := ha
  refine ⟨map F ((low).A L).toGrp (fam.A I).toGrp b t,
    map_intrinsicSubgroup_le F ((low).A L) (fam.A I) (Additive.ofMul b) ⟨t, ht, rfl⟩, ?_⟩
  change map F (fam.A I).toGrp (fam.P I) (fam.a I ≫ fam.l I)
      (map F ((low).A L).toGrp (fam.A I).toGrp b t) =
    map F Pₗ (fam.P I) rP (map F ((low).A L).toGrp Pₗ ((low).a L ≫ (low).l L) t)
  rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, ← Category.assoc b,
    hb, Category.assoc, ← fam.intrinsicNestedParabolicHom_levi hIQ, ← Category.assoc]

variable {K : Subgroup (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "C" => (fam.relativeSimpleRoots Q → ℝ)

set_option maxHeartbeats 1400000 in
/-- Normalized restriction after the outer split translation intertwines the normalized
inner parabolic actions. -/
theorem normalizedRelativeLeviSlice_normalizedAction (x : C) (k : K) (f : A → ℂ)
    (a : AdelicGroupPoints F Pₗ) :
    (low).normalizedAction L a (fam.normalizedRelativeLeviSlice x k f) =
      fam.normalizedRelativeLeviSlice x k (fam.normalizedAction I (map F Pₗ (fam.P I) rP a) f) := by
  funext m
  let t := (fam.relativeSplitCoordinatesEquiv Q).symm x
  let b := fam.relativeParabolicSplitPoint Q t
  let l := map F M (fam.P Q) (fam.l Q)
  let incM := map F M G j
  let aM := map F Pₗ M ((low).p L) a
  let aP := map F Pₗ (fam.P I) rP a
  have ha : map F (fam.P I) G (fam.p I) aP = incM aM := by
    dsimp only [aP, incM, aM]
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, fam.intrinsicNestedParabolicHom_comp hIQ]
  have ha' : map F (fam.P I) G (fam.p I) aP = map F (fam.P Q) G (fam.p Q) (l aM) := by
    rw [ha]
    exact map_comp_apply_of_hom (fam.l Q) aM
  have hmod := fam.nestedIntrinsicHalfModulus hIQ aP (l aM) a ha' ha
  have hcomm : Commute (fam.relativeSplitAdelicPoint Q x) (incM aM) := by
    unfold relativeSplitAdelicPoint
    exact (positivePointMap_commute F M (fam.A Q) (fam.a Q)
      (fam.isCompatible Q).splitComponent.1.2 t.val aM).map incM
  have hmul (u v : AdelicGroupPoints F (fam.P Q)) :
      fam.halfModulus Q (u * v) = fam.halfModulus Q u * fam.halfModulus Q v :=
    InducedInnerProductIntegrable.parameterPower_mul _ u v
  simp only [normalizedAction, normalizedRelativeLeviSlice, parameterPower_neg]
  change ((low).halfModulus L a)⁻¹ * ((fam.halfModulus Q (b * l (aM * m)))⁻¹ *
      f (fam.relativeSplitAdelicPoint Q x * incM (aM * m) * k.val)) =
    (fam.halfModulus Q (b * l m))⁻¹ * ((fam.halfModulus I aP)⁻¹ *
      f (map F (fam.P I) G (fam.p I) aP * (fam.relativeSplitAdelicPoint Q x * incM m * k.val)))
  rw [ha, map_mul incM, ← mul_assoc (fam.relativeSplitAdelicPoint Q x), hcomm.eq,
    map_mul l, hmod, hmul, hmul, hmul]
  simp only [mul_assoc, mul_inv_rev]
  ring

set_option maxHeartbeats 1200000 in
/-- The same exponent degree bound works after restriction along the intrinsic parabolic. -/
theorem hasExponent_normalizedRelativeLeviSlice (x : C) (k : K) {f : A → ℂ}
    {lam : ComplexCharacterParameter F (fam.P I)} (hf : fam.HasExponent I lam f) :
    (low).HasExponent L (fam.intrinsicNestedParameterEquiv hIQ lam)
      (fam.normalizedRelativeLeviSlice x k f) := by
  obtain ⟨n, hf⟩ := hf
  refine ⟨n, fun m => ?_⟩
  let z := fam.relativeSplitAdelicPoint Q x * map F M G j m * k.val
  let b := fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)
  let c := (fam.halfModulus Q (b * map F M (fam.P Q) (fam.l Q) m))⁻¹
  let D := realCharacterDualMap F Pₗ (fam.P I) rP
  obtain ⟨q, hq, hval⟩ := hf z
  refine ⟨c • (q ∘ D), Submodule.smul_mem _ _ (polynomialFunctions_comp_linear D hq), ?_⟩
  intro a ha
  let aP := map F Pₗ (fam.P I) rP a
  change (low).normalizedAction L a (fam.normalizedRelativeLeviSlice x k f) m *
      parameterPower F Pₗ (-((fam.intrinsicNestedParameterEquiv hIQ).toLinearMap lam)) a = _
  rw [fam.normalizedRelativeLeviSlice_normalizedAction hIQ, fam.intrinsicNestedParameterEquiv_toLinearMap hIQ,
    ← map_neg, parameterPower_parameterRestrict]
  change (c * fam.normalizedAction I aP f z) * parameterPower F (fam.P I) (-lam) aP =
    c * q (D (characterLog F Pₗ a))
  rw [mul_assoc, hval aP (fam.intrinsicNestedParabolicHom_positive hIQ ha), characterLog_map]

/-- Normalized outer Levi restriction preserves the exponent polynomial and its unitary label
under the full character-parameter equivalence for the intrinsic inner parabolic. -/
def IntrinsicParabolicExponentRestrictionStatement
    (K : Subgroup (AdelicGroupPoints F G)) : Prop :=
  (∀ lam : ComplexCharacterParameter F (fam.P I),
    parameterRealPart F Pₗ (fam.intrinsicNestedParameterEquiv hIQ lam) = 0 ↔
      parameterRealPart F (fam.P I) lam = 0) ∧
  ∀ (x : C) (k : K) (f : A → ℂ) (lam : ComplexCharacterParameter F (fam.P I)),
    fam.HasExponent I lam f →
      (low).HasExponent L (fam.intrinsicNestedParameterEquiv hIQ lam)
        (fam.normalizedRelativeLeviSlice x k f)

theorem intrinsicParabolicExponentRestriction (K : Subgroup (AdelicGroupPoints F G)) :
    fam.IntrinsicParabolicExponentRestrictionStatement hIQ K :=
  ⟨fam.intrinsicNestedParameterEquiv_realPart_zero_iff hIQ,
    fun x k _ _ h => fam.hasExponent_normalizedRelativeLeviSlice hIQ x k h⟩

end Langlands.Global.StandardParabolicFamily
