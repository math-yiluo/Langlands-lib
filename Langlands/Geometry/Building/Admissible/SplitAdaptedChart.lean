import Langlands.Geometry.Building.Admissible.IntegerAdapted
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.IntegerValuationRetractionDistance
import Langlands.Geometry.Building.RationalRootForms
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.Geometry.Metric.KPGeodesicUniquenessProof
import Langlands.GroupScheme.Rational.LeviSplitComponentRootDatumProof
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.RelativeRootsCharacterSpan

/-! # Torus translations in enlarged integer-valued apartments -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits
open Langlands.LinearAlgebra.RationalSpan

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)

/-- The translation vector of a split torus point is minus its character order. -/
def splitTorusTranslation (hT : IsSplitTorus T.toGrp) (s : rationalPoints T.toGrp) : V T :=
  (IntegerValuation.centralizerTranslation v (𝟙 T.toGrp)
    (Cartan.restrictionEvaluation_id_bijective hT) s).toAdd

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
@[simp] theorem eval_splitTorusTranslation (hT : IsSplitTorus T.toGrp)
    (s : rationalPoints T.toGrp) (χ : characterLattice T) :
    eval T χ (splitTorusTranslation (v := v) hT s) =
      -IntegerValuation.order v (rationalCharacterEval
        ((rationalCharacters.equivCharacterLattice T).symm χ) s) := by
  have h := IntegerValuation.eval_centralizerTranslation v (𝟙 T.toGrp)
    (Cartan.restrictionEvaluation_id_bijective hT) s
      ((rationalCharacters.equivCharacterLattice T).symm χ)
  simpa only [Cartan.characterRestriction, AddMonoidHom.comp_apply, characterRestrict_id,
    AddMonoidHom.id_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply,
    splitTorusTranslation] using h

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
/-- The translation vectors commute with homomorphisms of split tori. -/
theorem cocharacterMapReal_splitTorusTranslation (hT : IsSplitTorus T.toGrp)
    (hT' : IsSplitTorus T'.toGrp) (φ : T ⟶ T') (s : rationalPoints T.toGrp) :
    cocharacterMapReal φ (splitTorusTranslation (v := v) hT s) =
      splitTorusTranslation (v := v) hT' (rationalPoints.map (CommGroupScheme.groupHom φ) s) := by
  apply eq_of_sub_eq_zero
  apply Cartan.eq_zero_of_eval_eq_zero hT'
  intro χ
  rw [map_sub, eval_cocharacterMapReal_apply, eval_splitTorusTranslation,
    eval_splitTorusTranslation, ← rationalCharacterEval_characterRestrict]
  have hχ : (rationalCharacters.equivCharacterLattice T).symm (φ ≫ χ) =
      characterRestrict (CommGroupScheme.groupHom φ)
        ((rationalCharacters.equivCharacterLattice T').symm χ) := rfl
  rw [hχ, sub_self]

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
/-- The translation of a cocharacter point is the cocharacter scaled by the negative order. -/
theorem splitTorusTranslation_cocharacterPoints (hT : IsSplitTorus T.toGrp)
    (c : cocharacterLattice T) (t : kˣ) :
    splitTorusTranslation (v := v) hT (CocharacterUniformizer.cocharacterPoints k T c t) =
      (-IntegerValuation.order v t) ⊗ₜ[ℤ] c := by
  apply eq_of_sub_eq_zero
  apply Cartan.eq_zero_of_eval_eq_zero hT
  intro χ
  rw [map_sub, eval_splitTorusTranslation,
    CocharacterUniformizer.rationalCharacterEval_cocharacterPoints, eval_tmul]
  simp only [IntegerValuation.order, map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_mul]
  push_cast
  ring

/-- On the supplied apartment, split-torus translation agrees with centralizer translation. -/
theorem translation_map_splitTorus (s : rationalPoints B.S.toGrp) :
    (B.translation (rationalPoints.map B.centralizer.s s)).toAdd =
      splitTorusTranslation (v := v) B.isMaximalSplitTorus.1.1 s := by
  apply B.centralizer.bijective.injective
  apply AddMonoidHom.ext
  intro χ
  change eval B.S (Cartan.characterRestriction B.centralizer.s χ)
      (IntegerValuation.centralizerTranslation v B.centralizer.s B.centralizer.bijective
        (rationalPoints.map B.centralizer.s s)).toAdd =
    eval B.S (Cartan.characterRestriction B.centralizer.s χ)
      (splitTorusTranslation (v := v) B.isMaximalSplitTorus.1.1 s)
  rw [IntegerValuation.eval_centralizerTranslation]
  simp only [
    eval_splitTorusTranslation, Cartan.characterRestriction, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, rationalCharacterEval_characterRestrict]

/-- Reduced translations together with ambient character evaluations determine the full
translation vector. -/
theorem enlargedTranslation_injective : Function.Injective B.enlargedTranslation := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro w hw
  have hw₁ : (Submodule.Quotient.mk w : TranslationSpace B.i) = 0 :=
    congrArg Prod.fst (LinearMap.mem_ker.mp hw)
  have hw₂ : Cartan.restrictionEvaluation B.i w = 0 := by
    have h := congrArg (fun z : TranslationSpace B.i × EnlargedCentral v G =>
      EnlargedCentral.equiv v G z.2) (LinearMap.mem_ker.mp hw)
    change EnlargedCentral.equiv v G
        ((EnlargedCentral.equiv v G).symm (Cartan.restrictionEvaluation B.i w)) =
      EnlargedCentral.equiv v G 0 at h
    simpa only [LinearEquiv.apply_symm_apply, map_zero] using h
  have hspan := relativeRootsRestrictedCharactersSpan k G B.isConnectedReductive B.S B.i
    B.isMaximalSplitTorus
  have heval : ∀ a ∈ Submodule.span ℚ
      (toRat '' (relativeRoots B.i ∪ Set.range (torusCharacterRestrict B.i))),
      evalRat B.S a w = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨χ, hχ, rfl⟩ := ha
      rw [evalRat_toRat]
      rcases hχ with hroot | ⟨ψ, rfl⟩
      · exact mem_rootAnnihilator.mp ((Submodule.Quotient.mk_eq_zero _).mp hw₁) χ hroot
      · exact DFunLike.congr_fun hw₂ ψ
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul q a _ ha => simp [ha]
  change w = 0
  apply Cartan.eq_zero_of_eval_eq_zero B.isMaximalSplitTorus.1.1
  intro χ
  simpa only [evalRat_toRat] using heval (toRat χ) (hspan ▸ Submodule.mem_top)

@[simp] theorem enlargedChartTranslate_zero (h : rationalPoints H) (φ : T ⟶ B'.S)
    (y : B'.EnlargedApartment) :
    B'.enlargedChartTranslate h φ y 0 = B'.enlargedTranslatedApartmentMap h y := by
  simp [enlargedChartTranslate]

theorem enlargedChartTranslate_add (h : rationalPoints H) (φ : T ⟶ B'.S)
    (y : B'.EnlargedApartment) (w u : V T) :
    B'.enlargedChartTranslate h φ y (w + u) =
      B'.enlargedChartTranslate h φ
        (B'.enlargedTranslation (cocharacterMapReal φ w) +ᵥ y) u := by
  simp only [enlargedChartTranslate, map_add, add_vadd, add_comm w u]

/-- A point of the apartment torus acts by its translation on both factors. -/
theorem splitTorus_smul_enlargedApartmentMap (s : rationalPoints B.S.toGrp)
    (x : B.EnlargedApartment) :
    rationalPoints.map B.i s • B.enlargedTranslatedApartmentMap 1 x =
      B.enlargedTranslatedApartmentMap 1
        (B.enlargedTranslation (splitTorusTranslation (v := v) B.isMaximalSplitTorus.1.1 s) +ᵥ x) := by
  simp only [enlargedTranslatedApartmentMap, one_smul]
  apply Prod.ext
  · change rationalPoints.map B.i s • B.apartmentMap x.1 =
      B.apartmentMap ((Submodule.Quotient.mk
        (splitTorusTranslation (v := v) B.isMaximalSplitTorus.1.1 s) : TranslationSpace B.i) +ᵥ
          x.1)
    rw [← B.translation_map_splitTorus, ← B.centralizer_smul_apartmentMap,
      ← rationalPoints.map_comp_apply, B.centralizer.comp_eq]
  · apply (EnlargedCentral.equiv v G).injective
    apply AddMonoidHom.ext
    intro χ
    change EnlargedCentral.equiv v G (rationalPoints.map B.i s • x.2) χ =
      eval B.S (Cartan.characterRestriction B.i χ)
        (splitTorusTranslation (v := v) B.isMaximalSplitTorus.1.1 s) +
          EnlargedCentral.equiv v G x.2 χ
    rw [EnlargedCentral.smul_apply, eval_splitTorusTranslation, Cartan.characterRestriction,
      AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
      rationalCharacterEval_characterRestrict]
    abel

/-- The normalizer acts on the enlarged apartment with its usual linear part. -/
theorem normalizer_smul_enlarged_vadd (n : normalizerPoints B.i) (w : V B.S)
    (x : B.EnlargedApartment) :
    n • (B.enlargedTranslation w +ᵥ x) = B.enlargedTranslation (n • w) +ᵥ n • x := by
  apply Prod.ext
  · change n • ((Submodule.Quotient.mk w : TranslationSpace B.i) +ᵥ x.1) =
      (Submodule.Quotient.mk (n • w) : TranslationSpace B.i) +ᵥ n • x.1
    rw [B.apartment.smul_vadd, translationAction_mk]
  · apply (EnlargedCentral.equiv v G).injective
    apply AddMonoidHom.ext
    intro χ
    let c := IntegerValuation.order v (rationalCharacterEval χ (n : rationalPoints G))
    change eval B.S (torusCharacterRestrict B.i χ) w + EnlargedCentral.equiv v G x.2 χ - c =
      eval B.S (torusCharacterRestrict B.i χ) (n • w) + (EnlargedCentral.equiv v G x.2 χ - c)
    rw [eval_normalizer_smul, weylAction_torusCharacterRestrict]
    abel

/-- The base enlarged apartment map intertwines the normalizer actions. -/
theorem normalizer_smul_enlargedTranslatedApartmentMap
    (n : normalizerPoints B.i) (x : B.EnlargedApartment) :
    (n : rationalPoints G) • B.enlargedTranslatedApartmentMap 1 x =
      B.enlargedTranslatedApartmentMap 1 (n • x) := by
  simp only [enlargedTranslatedApartmentMap, one_smul]
  exact Prod.ext (B.normalizer_smul_apartmentMap n x.1) rfl

/-- In a chart containing a split torus, every point of the split torus acts by the
image of its real translation vector. -/
theorem splitTorus_smul_enlargedChartTranslate (hT : IsSplitTorus T.toGrp) {j : T.toGrp ⟶ H}
    {h : rationalPoints H} {φ : T ⟶ B'.S}
    (hj : j = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom)
    (y : B'.EnlargedApartment) (s : rationalPoints T.toGrp) (w : V T) :
    rationalPoints.map j s • B'.enlargedChartTranslate h φ y w =
      B'.enlargedChartTranslate h φ y (w + splitTorusTranslation (v := v) hT s) := by
  have hm : rationalPoints.map j s =
      h * rationalPoints.map B'.i (rationalPoints.map (CommGroupScheme.groupHom φ) s) * h⁻¹ := by
    rw [hj, rationalPoints.map_comp_apply, rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
    rfl
  let z := B'.enlargedTranslation (cocharacterMapReal φ w) +ᵥ y
  have ht := B'.splitTorus_smul_enlargedApartmentMap
    (rationalPoints.map (CommGroupScheme.groupHom φ) s) z
  rw [← cocharacterMapReal_splitTorusTranslation hT B'.isMaximalSplitTorus.1.1] at ht
  rw [hm, enlargedChartTranslate_add]
  simp only [enlargedChartTranslate, enlargedTranslatedApartmentMap, mul_smul, inv_smul_smul,
    one_smul] at ht ⊢
  exact congrArg (h • ·) ht

section ChartAgreement

attribute [local instance] rootDistanceFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace rootMetricSpace rootNormedAddTorsor

private theorem enlargedChartTranslate_fst_dist [MetricSpace B'.ReducedBuilding]
    [IsIsometricSMul (rationalPoints H) B'.ReducedBuilding] (hA : Isometry B'.apartmentMap)
    (h : rationalPoints H) (φ : T ⟶ B'.S) (y : B'.EnlargedApartment) (a b : V T) :
    dist (B'.enlargedChartTranslate h φ y a).1 (B'.enlargedChartTranslate h φ y b).1 =
      ‖(Submodule.Quotient.mk (cocharacterMapReal φ (a - b)) : TranslationSpace B'.i)‖ := by
  change dist
      (h • B'.apartmentMap
        ((Submodule.Quotient.mk (cocharacterMapReal φ a) : TranslationSpace B'.i) +ᵥ y.1))
      (h • B'.apartmentMap
        ((Submodule.Quotient.mk (cocharacterMapReal φ b) : TranslationSpace B'.i) +ᵥ y.1)) = _
  rw [dist_smul, hA.dist_eq, dist_vadd_cancel_right, dist_eq_norm, map_sub,
    Submodule.Quotient.mk_sub]

private theorem norm_mk_cocharacterMapReal_smul (φ : T ⟶ B'.S) (r : ℝ) (x : V T) :
    ‖(Submodule.Quotient.mk (cocharacterMapReal φ (r • x)) : TranslationSpace B'.i)‖ =
      |r| * ‖(Submodule.Quotient.mk (cocharacterMapReal φ x) : TranslationSpace B'.i)‖ := by
  rw [map_smul, Submodule.Quotient.mk_smul, norm_smul, Real.norm_eq_abs]

private theorem enlargedChartTranslate_snd_line (h : rationalPoints H) (φ : T ⟶ B'.S)
    (y : B'.EnlargedApartment) (a b : V T) (t : ℝ) :
    (B'.enlargedChartTranslate h φ y (a + t • (b - a))).2 =
      (B'.enlargedChartTranslate h φ y a).2 +
        t • ((B'.enlargedChartTranslate h φ y b).2 -
          (B'.enlargedChartTranslate h φ y a).2) := by
  let L : V T →ₗ[ℝ] EnlargedCentral v H :=
    (LinearMap.snd ℝ (TranslationSpace B'.i) (EnlargedCentral v H)).comp
      (B'.enlargedTranslation.comp (cocharacterMapReal φ))
  let c := (valuationHom v H h).toAdd
  change L (a + t • (b - a)) + y.2 - c =
    (L a + y.2 - c) + t • ((L b + y.2 - c) - (L a + y.2 - c))
  have h : (L b + y.2 - c) - (L a + y.2 - c) = L b - L a := by abel
  rw [map_add, map_smul, map_sub, h]
  abel

/-- Two enlarged charts containing the same split torus agree on all torus translates of
a common point. -/
theorem enlargedChartTranslate_eq (hT : IsSplitTorus T.toGrp)
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1) {j : T.toGrp ⟶ H}
    {h₁ h₂ : rationalPoints H} {φ₁ φ₂ : T ⟶ B'.S} {y₁ y₂ : B'.EnlargedApartment}
    (hj₁ : j = CommGroupScheme.groupHom φ₁ ≫ B'.i ≫ (H.innerIso h₁).hom)
    (hj₂ : j = CommGroupScheme.groupHom φ₂ ≫ B'.i ≫ (H.innerIso h₂).hom)
    (h0 : B'.enlargedTranslatedApartmentMap h₁ y₁ = B'.enlargedTranslatedApartmentMap h₂ y₂) :
    B'.enlargedChartTranslate h₁ φ₁ y₁ = B'.enlargedChartTranslate h₂ φ₂ y₂ := by
  obtain ⟨d, hsmul, hapt, hret⟩ := B'.exists_retractionDistance hunit
  obtain ⟨m, hm, _, hNPC, hi⟩ :=
    B'.exists_metric_of_retractionDistance (B'.hasCommonApartments hunit) hsmul hapt hret
  let : MetricSpace B'.ReducedBuilding := m
  let : IsIsometricSMul (rationalPoints H) B'.ReducedBuilding := hi
  have hA : Isometry B'.apartmentMap :=
    Isometry.of_dist_eq fun a b => (hm _ _).trans ((hapt a b).trans (B'.rootDistance_eq_dist a b))
  let C₁ := B'.enlargedChartTranslate h₁ φ₁ y₁
  let C₂ := B'.enlargedChartTranslate h₂ φ₂ y₂
  let E : Set (V T) := {w | C₁ w = C₂ w}
  have hint : ∀ a ∈ E, ∀ (c : cocharacterLattice T) (n : ℤ), a + (n : ℝ) ⊗ₜ[ℤ] c ∈ E := by
    rintro a ha c n
    obtain ⟨t, ht⟩ := hunit
    let s := CocharacterUniformizer.cocharacterPoints k T (-(n • c)) t
    have hs : splitTorusTranslation (v := v) hT s = (n : ℝ) ⊗ₜ[ℤ] c := by
      rw [splitTorusTranslation_cocharacterPoints, ht, tmul_neg, neg_tmul, neg_neg,
        ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
    have e₁ := B'.splitTorus_smul_enlargedChartTranslate hT hj₁ y₁ s a
    have e₂ := B'.splitTorus_smul_enlargedChartTranslate hT hj₂ y₂ s a
    rw [hs] at e₁ e₂
    change C₁ a = C₂ a at ha
    change B'.enlargedChartTranslate h₁ φ₁ y₁ _ = B'.enlargedChartTranslate h₂ φ₂ y₂ _
    rw [← e₁, ← e₂]
    exact congrArg (rationalPoints.map j s • ·) ha
  have hconv : ∀ a ∈ E, ∀ b ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + t • (b - a) ∈ E := by
    intro a ha b hb t ht0 ht1
    change C₁ a = C₂ a at ha
    change C₁ b = C₂ b at hb
    change C₁ _ = C₂ _
    apply Prod.ext
    · have d₁ : ∀ q r, dist (C₁ q).1 (C₁ r).1 =
          ‖(Submodule.Quotient.mk (cocharacterMapReal φ₁ (q - r)) : TranslationSpace B'.i)‖ :=
        B'.enlargedChartTranslate_fst_dist hA h₁ φ₁ y₁
      have d₂ : ∀ q r, dist (C₂ q).1 (C₂ r).1 =
          ‖(Submodule.Quotient.mk (cocharacterMapReal φ₂ (q - r)) : TranslationSpace B'.i)‖ :=
        B'.enlargedChartTranslate_fst_dist hA h₂ φ₂ y₂
      set x := b - a with hx
      have hN :
          ‖(Submodule.Quotient.mk (cocharacterMapReal φ₁ x) : TranslationSpace B'.i)‖ =
          ‖(Submodule.Quotient.mk (cocharacterMapReal φ₂ x) : TranslationSpace B'.i)‖ := by
        have hdist := d₁ b a
        rw [ha, hb, d₂] at hdist
        exact hdist.symm
      have hs₁ : a - (a + t • x) = (-t) • x := by rw [sub_add_cancel_left, neg_smul]
      have hs₂ : a + t • x - b = (t - 1) • x := by
        rw [hx, sub_smul, one_smul, smul_sub]
        abel
      have hs₃ : a - b = (-1 : ℝ) • x := by rw [hx, neg_one_smul, neg_sub]
      apply Metric.KP.eq_of_dist_eq_of_dist_add_eq hNPC (x := (C₁ a).1) (y := (C₁ b).1)
      · rw [d₁, ha, d₂, hs₁, norm_mk_cocharacterMapReal_smul,
          norm_mk_cocharacterMapReal_smul, hN]
      · rw [d₁, hb, d₂, hs₂, norm_mk_cocharacterMapReal_smul,
          norm_mk_cocharacterMapReal_smul, hN]
      · rw [d₁, d₁, d₁, hs₁, hs₂, hs₃, norm_mk_cocharacterMapReal_smul,
          norm_mk_cocharacterMapReal_smul, norm_mk_cocharacterMapReal_smul, abs_neg, abs_neg,
          abs_one, abs_of_nonneg ht0, abs_of_nonpos (by linarith : t - 1 ≤ 0)]
        ring
    · have h₁' : (C₁ (a + t • (b - a))).2 = (C₁ a).2 + t • ((C₁ b).2 - (C₁ a).2) :=
        B'.enlargedChartTranslate_snd_line h₁ φ₁ y₁ a b t
      have h₂' : (C₂ (a + t • (b - a))).2 = (C₂ a).2 + t • ((C₂ b).2 - (C₂ a).2) :=
        B'.enlargedChartTranslate_snd_line h₂ φ₂ y₂ a b t
      rw [h₁', h₂', ha, hb]
  have hreal : ∀ a ∈ E, ∀ (c : cocharacterLattice T) (r : ℝ), a + r ⊗ₜ[ℤ] c ∈ E := by
    intro a ha c r
    have hlo := hint a ha c ⌊r⌋
    have hhi := hint a ha c (⌊r⌋ + 1)
    have h := hconv _ hlo _ hhi (r - ⌊r⌋) (sub_nonneg.2 (Int.floor_le r))
      (by linarith [Int.lt_floor_add_one r])
    convert h using 1
    rw [add_sub_add_left_eq_sub, ← sub_tmul, Int.cast_add, Int.cast_one, add_sub_cancel_left,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, add_assoc, ← add_tmul, add_sub_cancel]
  have hall : ∀ x : V T, ∀ a ∈ E, a + x ∈ E := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r c => exact fun a ha => hreal a ha c r
    | add x y hx hy =>
      intro a ha
      rw [← add_assoc]
      exact hy _ (hx a ha)
  have hzero : (0 : V T) ∈ E := by
    change B'.enlargedChartTranslate h₁ φ₁ y₁ 0 = B'.enlargedChartTranslate h₂ φ₂ y₂ 0
    simpa only [enlargedChartTranslate_zero] using h0
  funext w
  have hw := hall w 0 hzero
  rwa [zero_add] at hw

end ChartAgreement

section ChartNormalizer

variable {f : G ⟶ H} {h : rationalPoints H} {φ : B.S ⟶ B'.S}

private theorem normalizer_chartTorusMap (hφ : IsChartTorusMap B B' f 1 h φ)
    (n : normalizerPoints B.i) :
    IsChartTorusMap B B' f 1 (rationalPoints.map f (n : rationalPoints G) * h)
      ((normalizingAut B.i n).inv ≫ φ) := by
  have hφ' : B.i ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom := by
    simpa only [IsChartTorusMap, innerIso_one_hom, Category.id_comp] using hφ
  have hn := isNormalizingPoint_normalizingAut B.i n
  have hc : f ≫ (H.innerIso (rationalPoints.map f (n : rationalPoints G))).hom =
      (G.innerIso (n : rationalPoints G)).hom ≫ f :=
    comp_innerIso_hom_comp f (n : rationalPoints G)
  have hσ : CommGroupScheme.groupHom (normalizingAut B.i n).inv ≫
      CommGroupScheme.groupHom (normalizingAut B.i n).hom = 𝟙 _ := by
    change CommGroupScheme.groupHom ((normalizingAut B.i n).inv ≫
      (normalizingAut B.i n).hom) = 𝟙 _
    rw [Iso.inv_hom_id]
    rfl
  unfold IsChartTorusMap
  rw [innerIso_one_hom, Category.id_comp, innerIso_mul_hom]
  calc
    B.i ≫ f = CommGroupScheme.groupHom (normalizingAut B.i n).inv ≫
        CommGroupScheme.groupHom (normalizingAut B.i n).hom ≫ B.i ≫ f := by
      rw [← Category.assoc, hσ, Category.id_comp]
    _ = CommGroupScheme.groupHom (normalizingAut B.i n).inv ≫
        (B.i ≫ (G.innerIso (n : rationalPoints G)).hom) ≫ f := by
      rw [hn, Category.assoc]
    _ = CommGroupScheme.groupHom (normalizingAut B.i n).inv ≫ B.i ≫ f ≫
        (H.innerIso (rationalPoints.map f (n : rationalPoints G))).hom := by
      rw [hc, Category.assoc]
    _ = CommGroupScheme.groupHom (normalizingAut B.i n).inv ≫
        (CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom) ≫
        (H.innerIso (rationalPoints.map f (n : rationalPoints G))).hom := by
      rw [← Category.assoc B.i, hφ']
    _ = _ := by
      change _ = (CommGroupScheme.groupHom (normalizingAut B.i n).inv ≫
        CommGroupScheme.groupHom φ) ≫ _
      simp only [Category.assoc]

private theorem cocharacterMapReal_normalizer_smul (n : normalizerPoints B.i) (w : V B.S) :
    cocharacterMapReal ((normalizingAut B.i n).inv ≫ φ) (n • w) = cocharacterMapReal φ w := by
  induction w using TensorProduct.inductionOn with
  | tmul r c =>
    change cocharacterMapReal _ (normalizerAction B.i n (r ⊗ₜ c)) = _
    rw [normalizerAction_tmul, cocharacterMapReal_tmul, cocharacterMapReal_tmul,
      Category.assoc, Iso.hom_inv_id_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]

/-- An orbit displacement of the base point determines the action of the normalizer on all
translates in the target chart. -/
theorem normalizer_smul_enlargedChartTranslate
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1)
    (hφ : IsChartTorusMap B B' f 1 h φ) (n : normalizerPoints B.i)
    (y : B'.EnlargedApartment) (u : V B.S)
    (hu : rationalPoints.map f (n : rationalPoints G) • B'.enlargedTranslatedApartmentMap h y =
      B'.enlargedChartTranslate h φ y u) (w : V B.S) :
    rationalPoints.map f (n : rationalPoints G) • B'.enlargedChartTranslate h φ y w =
      B'.enlargedChartTranslate h φ y (u + n • w) := by
  let g := rationalPoints.map f (n : rationalPoints G)
  let ψ := (normalizingAut B.i n).inv ≫ φ
  have hψ := B.normalizer_chartTorusMap B' hφ n
  have hψ' : B.i ≫ f = CommGroupScheme.groupHom ψ ≫ B'.i ≫ (H.innerIso (g * h)).hom := by
    simpa only [IsChartTorusMap, innerIso_one_hom, Category.id_comp] using hψ
  have hφ' : B.i ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom := by
    simpa only [IsChartTorusMap, innerIso_one_hom, Category.id_comp] using hφ
  have h₀ : B'.enlargedTranslatedApartmentMap (g * h) y =
      B'.enlargedTranslatedApartmentMap h
        (B'.enlargedTranslation (cocharacterMapReal φ u) +ᵥ y) := by
    change (g * h) • _ = _
    rw [mul_smul]
    exact hu
  have heq := B'.enlargedChartTranslate_eq B.isMaximalSplitTorus.1.1 hunit hψ' hφ' h₀
  rw [enlargedChartTranslate_add, ← heq]
  simp only [enlargedChartTranslate, enlargedTranslatedApartmentMap, mul_smul, g, ψ,
    B.cocharacterMapReal_normalizer_smul]

end ChartNormalizer

end Langlands.Geometry.Building.IntegerValuationBuildingData
