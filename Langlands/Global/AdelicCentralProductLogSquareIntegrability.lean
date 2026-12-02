import Langlands.Global.AdelicCentralProductLogHeight
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-! # Extending logarithmically weighted square integrability through the positive centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.PositiveRealTorus

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

private theorem integrable_inverseOneAddAbs :
    Integrable (fun t : ℝ => (1 + |t|)⁻¹ ^ 2) volume := by
  let w := fun t : ℝ => (1 + |t|)⁻¹ ^ 2
  have hRight : IntegrableOn w (Ioi 0) volume := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)
    let E := Homeomorph.addRight (1 : ℝ)
    have hmp : MeasurePreserving E volume volume := measurePreserving_add_right volume 1
    have hpre : E ⁻¹' Ioi 1 = Ioi 0 := by
      ext t
      change (1 < t + 1) ↔ 0 < t
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have h' := (hmp.integrableOn_comp_preimage E.measurableEmbedding).mpr h
    rw [hpre] at h'
    refine h'.congr_fun (fun t ht => ?_) measurableSet_Ioi
    change (t + 1) ^ (-2 : ℝ) = (1 + |t|)⁻¹ ^ 2
    have ht' : 0 < t := ht
    rw [Real.rpow_neg (by linarith : 0 ≤ t + 1), Real.rpow_two, inv_pow,
      abs_of_nonneg ht'.le, add_comm t]
  have hLeft : IntegrableOn w (Iio 0) volume := by
    let R := Homeomorph.neg ℝ
    have hmp : MeasurePreserving R volume volume := Measure.measurePreserving_neg volume
    have hpre : R ⁻¹' Ioi 0 = Iio 0 := by
      ext t
      change (0 < -t) ↔ t < 0
      exact neg_pos
    have h := (hmp.integrableOn_comp_preimage R.measurableEmbedding).mpr hRight
    rw [hpre] at h
    convert h using 1
    funext t
    change (1 + |t|)⁻¹ ^ 2 = (1 + |-t|)⁻¹ ^ 2
    rw [abs_neg]
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact hLeft.union ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hRight)

private theorem integrable_inverseCoordinateNorm {I : Type} [Fintype I] :
    Integrable (fun x : I → ℝ => (1 + ‖x‖)⁻¹ ^ (2 * Fintype.card I)) volume := by
  classical
  let w := fun t : ℝ => (1 + |t|)⁻¹ ^ 2
  have hProd : Integrable (fun x : I → ℝ => ∏ j, w (x j)) volume :=
    Integrable.fintype_prod (fun _ => integrable_inverseOneAddAbs)
  refine hProd.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have h : Continuous (fun x : I → ℝ => (1 + ‖x‖)⁻¹) :=
      ((continuous_const (y := (1 : ℝ))).add (continuous_norm : Continuous (norm : (I → ℝ) → ℝ))).inv₀
        (fun x => (zero_lt_one.trans_le (le_add_of_nonneg_right (norm_nonneg x))).ne')
    exact (h.pow _).aestronglyMeasurable
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖x‖)⁻¹ ^ (2 * Fintype.card I))]
  calc
    _ = ∏ _j : I, (1 + ‖x‖)⁻¹ ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ ∏ j, w (x j) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      have hnorm : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f := x) j
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by positivity) (by linarith)) _

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {N r : ℕ} (rho : MatrixRepresentation G (Fin N))
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  [(characterRestrict i).range.FiniteIndex]
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)))
  (hi : Function.Injective (characterRestrict i)) (hc : IsCentral i)

local notation "A" => intrinsicSubgroup F T
local notation "Q" => RationalQuotient F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "logA" => positiveLogCoordinateEquiv F T (ULift (Fin r)) e
local notation "σ" => rationalLogHeight F G rho
local notation "ν" => normOneRationalQuotientHaarMeasure F G
local notation "μ" => rationalQuotientHaarMeasure F G
local notation "μA" => normalizedPositiveHaarMeasure F G T i hi (ULift (Fin r)) e hc
local notation "X" => (ULift (Fin r) → ℝ)
local notation "cmp" => rationalQuotientDecomposition F G T i hi (ULift (Fin r)) e hc

set_option maxHeartbeats 1200000 in
omit [IsAffineHom G.X.hom] in
private theorem integrable_inverseCentreWeight :
    Integrable (fun a : A => (1 + ‖(logA a).toAdd‖)⁻¹ ^ (2 * r)) μA := by
  let logH : A ≃ₜ X := (logA).toHomeomorph.trans (Homeomorph.refl _)
  let : IsTopologicalGroup A := positiveIsTopologicalGroup F T (ULift (Fin r)) e
  let : (μA).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure F G T i hi
    (ULift (Fin r)) e hc
  let νA := Measure.map logH μA
  let : νA.IsAddHaarMeasure := InducedInnerProductGram.isAddHaarMeasure_map_of_map_mul μA logH
    (fun a b => by change (logA (a * b)).toAdd = _; rw [map_mul]; rfl)
  have hmp : MeasurePreserving logH μA νA := ⟨logH.continuous.measurable, rfl⟩
  change Integrable ((fun x : X => (1 + ‖x‖)⁻¹ ^ (2 * r)) ∘ logH) μA
  apply (hmp.integrable_comp_emb logH.measurableEmbedding).mpr
  rw [show νA = (Measure.addHaarScalarFactor νA volume : ℝ≥0∞) • volume from
    Measure.isAddLeftInvariant_eq_smul _ _]
  have h : Integrable (fun x : X => (1 + ‖x‖)⁻¹ ^ (2 * r)) volume := by
    simpa only [Fintype.card_ulift, Fintype.card_fin] using
      (integrable_inverseCoordinateNorm (I := ULift (Fin r)))
  exact h.smul_measure_nnreal

private theorem div_pow_le_of_product_bounds {u B X₀ Y₀ S₀ C : ℝ} {m d r : ℕ}
    (hX : 0 < X₀) (hY : 0 < Y₀) (hS : 0 < S₀) (hC : 0 ≤ C)
    (hA : X₀ ≤ C * S₀) (hB : Y₀ ≤ C * S₀) (h : u ≤ X₀ ^ d * |B|) :
    u / S₀ ^ (m + d + r) ≤ (C ^ (m + d + r) * (|B| / Y₀ ^ m)) * X₀⁻¹ ^ r := by
  apply (div_le_iff₀ (pow_pos hS _)).mpr
  have hXY : X₀ ^ (d + r) * Y₀ ^ m ≤ (C * S₀) ^ (m + d + r) := by
    calc
      _ ≤ (C * S₀) ^ (d + r) * (C * S₀) ^ m := by gcongr
      _ = _ := by rw [← pow_add, add_comm (d + r), ← add_assoc]
  have hbound := mul_le_mul_of_nonneg_left hXY (abs_nonneg B)
  have he : C ^ (m + d + r) * (|B| / Y₀ ^ m) * X₀⁻¹ ^ r * S₀ ^ (m + d + r) =
      (|B| * (C * S₀) ^ (m + d + r)) / (X₀ ^ r * Y₀ ^ m) := by
    rw [mul_pow, inv_pow]
    field_simp [ne_of_gt hX, ne_of_gt hY]
  rw [he, le_div_iff₀ (mul_pos (pow_pos hX _) (pow_pos hY _))]
  calc
    _ ≤ (X₀ ^ d * |B|) * (X₀ ^ r * Y₀ ^ m) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg hX.le _) (pow_nonneg hY.le _))
    _ = |B| * (X₀ ^ (d + r) * Y₀ ^ m) := by rw [pow_add]; ring
    _ ≤ _ := hbound

/-- A polynomial bound in the positive centre with a logarithmically weighted square-integrable
norm-one majorant gives logarithmically weighted square integrability on the full quotient. -/
def CentralProductLogSquareIntegrabilityStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›;
  0 < N → IsClosedSubgroup rho →
  ∀ (f : AdelicGroupPoints F G → ℂ), Continuous f → IsLeftInvariantUnder F G Γ f →
    ∀ (d m : ℕ) (b : Q₁ → ℝ),
      MemLp (fun q => b q / σ (normOneQuotientInclusion F G q) ^ m) 2 ν →
      (∀ (a : A) (q : Q₁),
        ‖f (cmp (a, q)).out‖ ≤ (1 + ‖(logA a).toAdd‖) ^ d * |b q|) →
      ∃ m', MemLp (fun q : Q => f q.out / (σ q : ℂ) ^ m') 2 μ

set_option maxHeartbeats 4000000 in
theorem centralProductLogSquareIntegrability : CentralProductLogSquareIntegrabilityStatement rho T i e hi hc := by
  intro hN hrho f hf hinv d m b hb hBound
  obtain ⟨C, hC, hHeight⟩ := centralProductLogHeight rho T i e hi hc hN hrho
  let : SigmaFinite μA := normalizedPositiveHaarMeasure_sigmaFinite F G T i hi (ULift (Fin r)) e hc
  let D := cmp
  let p := m + d + r
  let u (q : Q₁) := b q / σ (normOneQuotientInclusion F G q) ^ m
  let aWeight (a : A) := (1 + ‖(logA a).toAdd‖)⁻¹ ^ (2 * r)
  let Fw (q : Q) := f q.out / (σ q : ℂ) ^ p
  have hFw : AEStronglyMeasurable Fw μ := by
    apply Measurable.aestronglyMeasurable
    have hOut := InducedInnerProductSesquilinear.continuous_out Γ f hf hinv
    exact hOut.measurable.div ((Complex.continuous_ofReal.measurable.comp
      (measurable_rationalLogHeight rho)).pow_const p)
  have hprod : Integrable (fun z : A × Q₁ => (C ^ p) ^ 2 * (aWeight z.1 * ‖u z.2‖ ^ 2))
      ((μA).prod ν) :=
    ((integrable_inverseCentreWeight T i e hi hc).mul_prod (hb.integrable_norm_pow (by norm_num))).const_mul _
  have hmp : MeasurePreserving D ((μA).prod ν) μ :=
    measurePreserving_rationalQuotientDecomposition F G T i hi (ULift (Fin r)) e hc
  have hpt (a : A) (q : Q₁) : ‖Fw (D (a, q))‖ ^ 2 ≤ (C ^ p) ^ 2 * (aWeight a * ‖u q‖ ^ 2) := by
    let A₀ := 1 + ‖(logA a).toAdd‖
    let Y := σ (normOneQuotientInclusion F G q)
    let S := σ (D (a, q))
    have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
    have hY : 0 < Y := zero_lt_one.trans_le (one_le_rationalLogHeight rho _)
    have hS : 0 < S := zero_lt_one.trans_le (one_le_rationalLogHeight rho _)
    have hCtrl : ‖f (D (a, q)).out‖ / S ^ p ≤ (C ^ p * (|b q| / Y ^ m)) * A₀⁻¹ ^ r :=
      div_pow_le_of_product_bounds hA₀ hY hS (zero_le_one.trans hC)
        (hHeight a q).1 (hHeight a q).2 (hBound a q)
    have hu : ‖u q‖ = |b q| / Y ^ m := by
      dsimp only [u]
      rw [norm_div, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hY.le]
    have hw : ‖Fw (D (a, q))‖ = ‖f (D (a, q)).out‖ / S ^ p := by
      dsimp only [Fw]
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS.le]
    rw [← hu, ← hw] at hCtrl
    calc
      _ ≤ ((C ^ p * ‖u q‖) * A₀⁻¹ ^ r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hCtrl 2
      _ = _ := by simp only [aWeight, A₀, mul_pow, ← pow_mul, Nat.mul_comm r 2]; ring
  have hint : Integrable (fun q => ‖Fw q‖ ^ 2) μ := by
    apply (hmp.integrable_comp_emb D.toMeasurableEquiv.measurableEmbedding).mp
    refine hprod.mono' ((hFw.norm.pow 2).comp_measurePreserving hmp) (Filter.Eventually.of_forall fun z => ?_)
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt z.1 z.2)
  refine ⟨p, (integrable_norm_rpow_iff (p := 2) hFw (by norm_num) (by norm_num)).mp ?_⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hint

end Langlands.Global.PositiveRealTorus

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions PositiveRealTorus RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 3000000 in
/-- An automorphic function with a unitary central character satisfies the full logarithmic
square-integrability condition if its norm-one restriction satisfies a logarithmic weight. -/
theorem isLogSquareIntegrableAutomorphicForm_of_normOne
    (hG : IsConnectedReductive G) {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
    (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {K : Subgroup (AdelicGroupPoints F G)} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    {hcalc : AdelicDifferentialCommutator F G hsmooth} {f : AdelicGroupPoints F G → ℂ}
    (hf : IsAutomorphicFunctionOn F G hsmooth hcalc (AdelicGroupPoints.rationalSubgroup F G)
      (K.comap (ofInfinite F G).toMonoidHom) rho f)
    (hχ : ∃ lam : RealCharacterParameter F G,
      ∀ a ∈ canonicalSubgroup F G, ∀ g : AdelicGroupPoints F G,
        f (a * g) = parameterPower F G (imaginaryParameter F G lam) a * f g)
    (hNorm : ∃ m : ℕ, MemLp (fun q : NormOneRationalQuotient F G =>
      f (q.out : normOneSubgroup F G).val /
        (rationalLogHeight F G rho (normOneQuotientInclusion F G q) : ℂ) ^ m)
      2 (normOneRationalQuotientHaarMeasure F G)) :
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc f := by
  classical
  refine ⟨hf, hχ, ?_⟩
  obtain ⟨lam, hlam⟩ := hχ
  obtain ⟨m, hm⟩ := hNorm
  let : Smooth G.X.hom := hG.smooth
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have ht : IsSplitComponent i := isSplitComponent_canonicalComponent F G
  have hi : Function.Injective (characterRestrict i) :=
    canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F G hG
  obtain ⟨I, hI, ⟨e₀⟩⟩ := ht.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let r := Fintype.card I
  let t : ULift (Fin r) ≃ I := Equiv.ulift.trans (Fintype.equivFin I).symm
  let e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ t)
  let Γ := AdelicGroupPoints.rationalSubgroup F G
  let b (q : NormOneRationalQuotient F G) := ‖f (q.out : normOneSubgroup F G).val‖
  have hb : MemLp (fun q : NormOneRationalQuotient F G =>
      b q / rationalLogHeight F G rho (normOneQuotientInclusion F G q) ^ m)
      2 (normOneRationalQuotientHaarMeasure F G) := by
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun q => ?_) hm.norm
    dsimp only [b]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg
      (zero_le_one.trans (one_le_rationalLogHeight rho _))]
  change ∃ m', MemLp (fun q : RationalQuotient F G => f q.out /
      (rationalLogHeight F G rho q : ℂ) ^ m') 2 (rationalQuotientHaarMeasure F G)
  refine centralProductLogSquareIntegrability rho T i e hi ht.1.2 hN hrho f hf.2.1.1 hf.1 0 m b hb ?_
  intro a q
  let y := positivePointMap F G T i a
  have hy : y ∈ canonicalSubgroup F G := by
    rw [← imageSubgroup_eq_canonicalSubgroup ht]
    exact ⟨a.val, a.property, rfl⟩
  let D := rationalQuotientDecomposition F G T i hi (ULift (Fin r)) e ht.1.2
  let n := (q.out : normOneSubgroup F G)
  have hq : D (a, q) = LeftCosetSpace.mk Γ (y * n.val) := by
    rw [← show LeftCosetSpace.mk (rationalNormOneSubgroup F G) n = q from Quotient.out_eq q]
    exact rationalQuotientDecomposition_mk F G T i hi (ULift (Fin r)) e ht.1.2 a n
  change ‖f (D (a, q)).out‖ ≤ (_ : ℝ) ^ (0 : ℕ) * |b q|
  rw [hq, InducedInnerProductSesquilinear.out_mk_apply Γ f hf.1, hlam y hy, norm_mul,
    ConstantTermDecay.norm_parameterPower_imaginaryParameter, pow_zero, one_mul, one_mul]
  exact le_abs_self _

end Langlands.Global
