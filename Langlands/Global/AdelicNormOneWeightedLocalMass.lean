import Langlands.Global.AdelicNormOneTemperedPairingBounds
import Langlands.Global.AdelicLocalL2DerivativeBoundProof
import Mathlib.Topology.Order.Monotone

/-! # Compact local mass on the norm-one quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints PositiveRealTorus RepresentationGrowth
  Automorphic.GroupSchemeFunctions InfiniteAdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "ΓG" => rationalSubgroup F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "dA" => (Measure.haar : Measure A)
local notation "σ" => adelicLogHeight F G rho
local notation "τ" => fun q : Q => rationalLogHeight F G rho (normOneQuotientInclusion F G q)
local notation "rep" => fun q : Q => (Quotient.out q : A₁).val
local notation "T" => RestrictionSplitCentre.canonicalTorus F G
local notation "j" => RestrictionSplitCentre.canonicalComponent F G

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem rationalLogHeight_eq_iInf (x : RationalQuotient F G) :
    rationalLogHeight F G rho x = ⨅ r : ΓG, σ (r.val * x.out) := by
  let H (t : ℝ) := 1 + Real.log (max 1 t)
  have hc : Continuous H := continuous_const.add
    ((continuous_const.max continuous_id).log (fun _ => (lt_max_of_lt_left one_pos).ne'))
  have hm : Monotone H := fun a b hab => add_le_add_right
    (Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl hab)) _
  let u (r : ΓG) := adelicSourceNorm F G rho (r.val * x.out)
  have hb : BddBelow (range u) := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst N
      refine ⟨u 1, forall_mem_range.mpr fun r => le_of_eq ?_⟩
      unfold u adelicSourceNorm
      congr 1
      exact Subsingleton.elim _ _
    · exact ⟨0, forall_mem_range.mpr fun r => (adelicSourceNorm_pos F G rho hN _).le⟩
  exact Monotone.map_ciInf_of_continuousAt hc.continuousAt hm hb

/-- The logarithmic quotient height changes by a bounded factor under all right
translations in a fixed compact set. -/
theorem exists_rationalLogHeight_rightTranslate_le_of_isCompact {S : Set A} (hS : IsCompact S) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s ∈ S, ∀ x : RationalQuotient F G,
      rationalLogHeight F G rho (LeftCosetSpace.rightTranslate ΓG s x) ≤
        B * rationalLogHeight F G rho x := by
  obtain ⟨L, hL, hAdd⟩ := exists_adelicLogHeight_mul_le_add rho
  obtain ⟨M, hM⟩ := (hS.image (continuous_adelicLogHeight rho)).bddAbove
  let C := max M 0 + L
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) hL
  refine ⟨1 + C, le_add_of_nonneg_right hC, fun s hs x => ?_⟩
  have h₁ := one_le_rationalLogHeight rho x
  have hσs : σ s ≤ max M 0 := (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hBound (r : ΓG) :
      rationalLogHeight F G rho (LeftCosetSpace.rightTranslate ΓG s x) ≤
        σ (r.val * x.out) + C := by
    have he : LeftCosetSpace.rightTranslate ΓG s x = LeftCosetSpace.mk ΓG (r.val * x.out * s) := by
      rw [mul_assoc, LeftCosetSpace.mk_subgroup_mul ΓG r (x.out * s)]
      conv_lhs => rw [← Quotient.out_eq x]
      rfl
    exact (he ▸ rationalLogHeight_mk_le rho _).trans ((hAdd _ _).trans (by dsimp [C]; linarith))
  have hInf : rationalLogHeight F G rho (LeftCosetSpace.rightTranslate ΓG s x) - C ≤
      rationalLogHeight F G rho x := by
    rw [rationalLogHeight_eq_iInf rho x]
    exact le_ciInf fun r => sub_le_iff_le_add.mpr (hBound r)
  nlinarith [mul_nonneg hC (sub_nonneg.mpr h₁)]

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem normOneRationalRestriction_rightTranslate {f : A → ℂ}
    (hf : IsLeftInvariantUnder F G ΓG f) (s : A₁) (q : Q) :
    normOneRationalRestriction f (LeftCosetSpace.rightTranslate Γ s q) = f (rep q * s.val) := by
  calc
    _ = normOneRationalRestriction f (LeftCosetSpace.rightTranslate Γ s (LeftCosetSpace.mk Γ q.out)) :=
      congrArg (fun x => normOneRationalRestriction f (LeftCosetSpace.rightTranslate Γ s x))
        (Quotient.out_eq q).symm
    _ = _ := normOneRationalRestriction_mk hf (q.out * s)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem continuous_normOneRightShift {f : A → ℂ} (hc : Continuous f)
    (hf : IsLeftInvariantUnder F G ΓG f) :
    Continuous (fun p : Q × A => f (rep p.1 * p.2)) := by
  have h := LeftCosetSpace.continuous_out_of_invariant Γ
    (fun (s : A) (x : A₁) => f (x.val * s))
    (hc.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)) (by
      intro s r hr x
      obtain ⟨a, ha⟩ := hr
      have ha' := congrArg Subtype.val ha
      change f ((r.val * x.val) * s) = f (x.val * s)
      exact (congrArg f (mul_assoc _ _ _)).trans (hf _ ⟨a, ha'⟩ _))
  have hSwap : Continuous (fun p : Q × A => (p.2, p.1)) := continuous_snd.prodMk continuous_fst
  exact (h.comp hSwap).congr (fun _ => rfl)

set_option maxHeartbeats 1500000 in
private theorem weightedLocalMass_integral_lt_top (hG : IsConnectedReductive G)
    {f : A → ℂ} (hf : Continuous f) (hInv : IsLeftInvariantUnder F G ΓG f)
    (hCentre : ∀ z : RestrictionSplitCentre.canonicalSubgroup F G, ∀ g : A, ‖f (z.val * g)‖ = ‖f g‖)
    (m : ℕ) (hm : MemLp (fun q => normOneRationalRestriction f q * ((τ q : ℝ) : ℂ) ^ m) 2 dG)
    {S : Set A} (hS : IsCompact S) :
    ∫⁻ q, (∫⁻ s in S, ‖f (rep q * s)‖ₑ ^ (2 : ℕ) ∂dA) *
      ENNReal.ofReal (τ q ^ (2 * m)) ∂dG < ∞ := by
  let := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  let := AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  let : IsFiniteMeasure (Measure.restrict dA S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (show dA S < ∞ from hS.measure_lt_top)⟩
  have hSplit := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  have hT : IsSplitTorus (T).toGrp := hSplit.1.1.1
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let : Fintype I := Fintype.ofFinite _
  let := RestrictionSplitCentre.canonical_finiteIndex F G hG
  let hi := RestrictionSplitCentre.canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let pr := normOneProjection F G T j hi I e hSplit.1.2
  obtain ⟨B, hB, hTranslate⟩ := exists_rationalLogHeight_rightTranslate_le_of_isCompact rho
    (((hS.image pr.continuous).inv).image continuous_subtype_val)
  have hBpos : 0 ≤ B := zero_le_one.trans hB
  have hτ (q : Q) : 0 ≤ τ q := zero_le_one.trans (one_le_rationalLogHeight rho _)
  have hTm : Measurable τ := (measurable_rationalLogHeight rho).comp
    (continuous_normOneQuotientInclusion F G).measurable
  let J := fun q : Q => ‖normOneRationalRestriction f q * ((τ q : ℝ) : ℂ) ^ m‖ₑ ^ (2 : ℕ)
  have hJ : Measurable J := (((continuous_normOneRationalRestriction hf hInv).measurable.mul
    ((Complex.measurable_ofReal.comp hTm).pow_const _)).enorm).pow_const _
  have hJint : ∫⁻ q, J q ∂dG < ∞ := by
    have h := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hm.aestronglyMeasurable] at h
    have hPow : (∫⁻ q, J q ∂dG) ^ (1 / (2 : ℝ)) < ⊤ := by
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, J] using h
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.top_rpow_of_pos (by norm_num)] at hPow
    exact lt_irrefl _ hPow
  have hJForm (q : Q) : J q = ‖normOneRationalRestriction f q‖ₑ ^ (2 : ℕ) *
      ENNReal.ofReal (τ q ^ (2 * m)) := by
    change ‖normOneRationalRestriction f q * ((τ q : ℝ) : ℂ) ^ m‖ₑ ^ (2 : ℕ) = _
    rw [enorm_mul, enorm_pow, mul_pow, ← pow_mul, mul_comm m 2]
    have hNorm : ‖((τ q : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (τ q) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hτ q)]
    rw [hNorm, ENNReal.ofReal_pow (hτ q)]
  let V (p : Q × A) : ℝ≥0∞ := ‖f (rep p.1 * p.2)‖ₑ ^ (2 : ℕ) *
    ENNReal.ofReal (τ p.1 ^ (2 * m))
  have hV : Measurable V := ((continuous_normOneRightShift hf hInv).measurable.enorm.pow_const _).mul
      (ENNReal.measurable_ofReal.comp ((hTm.comp measurable_fst).pow_const _))
  have hNorm (q : Q) (s : A) : ‖f (rep q * s)‖ =
      ‖normOneRationalRestriction f (LeftCosetSpace.rightTranslate Γ (pr s) q)‖ := by
    rw [normOneRationalRestriction_rightTranslate hInv]
    let z := positiveFactor F G T j hi I e s
    have hz : positivePointMap F G T j z ∈ RestrictionSplitCentre.canonicalSubgroup F G := by
      rw [RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup]
      exact ⟨z.val, z.property, rfl⟩
    conv_lhs => rw [← positivePointMap_mul_normOneFactor F G T j hi I e s]
    rw [← mul_assoc, (positivePointMap_commute F G T j hSplit.1.2 z (rep q)).eq.symm,
      mul_assoc, hCentre ⟨_, hz⟩]
    rfl
  have hBound (s : A) (hs : s ∈ S) : ∫⁻ q, V (q, s) ∂dG ≤
      ENNReal.ofReal (B ^ (2 * m)) * ∫⁻ q, J q ∂dG := by
    let r := LeftCosetSpace.rightTranslate Γ (pr s)
    have hr := measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (pr s)
    have hsInv : ((pr s)⁻¹).val ∈ Subtype.val '' (pr '' S)⁻¹ :=
      ⟨(pr s)⁻¹, by simpa using show pr s ∈ pr '' S from ⟨s, hs, rfl⟩, rfl⟩
    have hHeight (q : Q) : τ q ≤ B * τ (r q) := by
      have h := hTranslate _ hsInv (normOneQuotientInclusion F G (r q))
      rw [← normOneQuotientInclusion_rightTranslate] at h
      have hEq : LeftCosetSpace.rightTranslate Γ (pr s)⁻¹ (r q) = q := by
        obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
        change LeftCosetSpace.mk Γ (x * pr s * (pr s)⁻¹) = LeftCosetSpace.mk Γ x
        rw [mul_inv_cancel_right]
      rw [hEq] at h
      exact h
    calc (∫⁻ q, V (q, s) ∂dG) ≤ ∫⁻ q, ENNReal.ofReal (B ^ (2 * m)) * J (r q) ∂dG := by
          apply lintegral_mono
          intro q
          have hE : ‖f (rep q * s)‖ₑ = ‖normOneRationalRestriction f (r q)‖ₑ := by
            simp only [← ofReal_norm, hNorm q s, r]
          change ‖f (rep q * s)‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (τ q ^ (2 * m)) ≤
            ENNReal.ofReal (B ^ (2 * m)) * J (r q)
          rw [hJForm, hE, mul_left_comm, ← ENNReal.ofReal_mul (pow_nonneg hBpos _), ← mul_pow]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hτ q) (hHeight q) _)) _
      _ = _ := by
        have hR : Measurable (fun q : Q => J (r q)) := hJ.comp hr.measurable
        rw [lintegral_const_mul _ hR]
        exact congrArg (_ * ·) (hr.lintegral_comp hJ)
  have hswap : (∫⁻ q, ∫⁻ s in S, V (q, s) ∂dA ∂dG) = ∫⁻ s in S, ∫⁻ q, V (q, s) ∂dG ∂dA :=
    lintegral_lintegral_swap hV.aemeasurable
  calc (∫⁻ q, (∫⁻ s in S, ‖f (rep q * s)‖ₑ ^ (2 : ℕ) ∂dA) *
        ENNReal.ofReal (τ q ^ (2 * m)) ∂dG) = ∫⁻ q, ∫⁻ s in S, V (q, s) ∂dA ∂dG := by
          apply lintegral_congr
          intro q
          exact (lintegral_mul_const _ (((hf.comp (continuous_const.mul continuous_id)).measurable.enorm).pow_const _)).symm
    _ = _ := hswap
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (B ^ (2 * m)) * ∫⁻ q, J q ∂dG ∂dA :=
      lintegral_mono_ae ((ae_restrict_iff' hS.measurableSet).mpr (Eventually.of_forall hBound))
    _ < ∞ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJint) hS.measure_lt_top

omit [IsAffineHom G.X.hom] in
private theorem lintegral_set_mul_left_le (f : A → ℝ≥0∞) {S W : Set A}
    (hS : MeasurableSet S) (hW : MeasurableSet W) {w : A} (hw : w • S ⊆ W) :
    ∫⁻ s in S, f (w * s) ∂dA ≤ ∫⁻ t in W, f t ∂dA := by
  rw [← lintegral_indicator hS, ← lintegral_indicator hW,
    ← lintegral_mul_left_eq_self _ w⁻¹]
  apply lintegral_mono
  intro t
  change S.indicator (fun s => f (w * s)) (w⁻¹ * t) ≤ W.indicator f t
  by_cases ht : w⁻¹ * t ∈ S
  · have ht' : t ∈ W := hw ⟨_, ht, by change w * (w⁻¹ * t) = t; rw [mul_inv_cancel_left]⟩
    rw [indicator_of_mem ht, indicator_of_mem ht', mul_inv_cancel_left]
  · rw [indicator_of_notMem ht]
    exact zero_le

section Derivatives

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (K : Subgroup (AdelicGroupPoints F G)) (hG : IsConnectedReductive G)
  (hK : IsMaximalCompactSubgroup F G K)
  (f : AdelicGroupPoints F G → ℂ)
  (hAuto : IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
    (K.comap (ofInfinite F G).toMonoidHom) rho f)

include hG hK hAuto in
private theorem exists_localMass_derivative_bound (D : List (smoothModel F d))
    {W : Set A} (hW : IsCompact W) :
    ∃ (S : Set A) (c : ℝ≥0), IsCompact S ∧ ∀ (q : Q) (w : A), w ∈ W →
      ‖adelicIteratedDirectionalValue hsmooth D f (rep q * w)‖ₑ ^ (2 : ℕ) ≤
        (c : ℝ≥0∞) * ∫⁻ s in S, ‖f (rep q * s)‖ₑ ^ (2 : ℕ) ∂dA := by
  obtain ⟨S, c, hS, hB⟩ := adelicLocalL2DerivativeBound F G hG K hsmooth hcalc hK f
    hAuto.1 hAuto.2.1 hAuto.2.2.1 hAuto.2.2.2.1 D
  let V := W * S
  have hV : IsCompact V := hW.mul hS
  refine ⟨V, c, hV, fun q w hw => (hB (rep q * w)).trans ?_⟩
  have hsub : w • S ⊆ V := by
    rintro _ ⟨s, hs, rfl⟩
    exact Set.mul_mem_mul hw hs
  have h := lintegral_set_mul_left_le (fun t => ‖f (rep q * t)‖ₑ ^ (2 : ℕ))
    hS.measurableSet hV.measurableSet hsub
  exact mul_le_mul_right (by simpa only [← mul_assoc] using h) _

/-- A square-integrable logarithmic moment controls every right derivative word,
locally uniformly over compact right translates of each norm-one class. The norm
of the test is invariant under the canonical split centre. -/
def NormOneWeightedDerivativeMajorantStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›;
  ∀ (f : A → ℂ),
    IsAutomorphicFunctionOn F G hsmooth hcalc ΓG (K.comap (ofInfinite F G).toMonoidHom) rho f →
    (∀ z : RestrictionSplitCentre.canonicalSubgroup F G, ∀ g : A, ‖f (z.val * g)‖ = ‖f g‖) →
    ∀ (m : ℕ), MemLp (fun q => normOneRationalRestriction f q * ((τ q : ℝ) : ℂ) ^ m) 2 dG →
    ∀ (D : List (smoothModel F d)) (W : Set A), IsCompact W →
    ∃ b : Q → ℝ, MemLp b 2 dG ∧
      ∀ᵐ q : Q ∂dG, ∀ w ∈ W, ‖adelicIteratedDirectionalValue hsmooth D f (rep q * w)‖ * τ q ^ m ≤ b q

set_option maxHeartbeats 1000000 in
include hG hK in
theorem normOneWeightedDerivativeMajorant : NormOneWeightedDerivativeMajorantStatement rho hsmooth hcalc K := by
  intro f hAuto hCentre m hm D W hW
  have hf : Continuous f := hAuto.2.1.1
  obtain ⟨S, c, hS, hBound⟩ := exists_localMass_derivative_bound rho hsmooth hcalc K hG hK f hAuto D hW
  let L (q : Q) := (∫⁻ s in S, ‖f (rep q * s)‖ₑ ^ (2 : ℕ) ∂dA) * ENNReal.ofReal (τ q ^ (2 * m))
  let M (q : Q) := (c : ℝ≥0∞) * L q
  let : IsFiniteMeasure (Measure.restrict dA S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (show dA S < ∞ from hS.measure_lt_top)⟩
  have hTm : Measurable τ := (measurable_rationalLogHeight rho).comp
    (continuous_normOneQuotientInclusion F G).measurable
  have hMass : Measurable (fun q : Q => ∫⁻ s in S, ‖f (rep q * s)‖ₑ ^ (2 : ℕ) ∂dA) :=
    ((continuous_normOneRightShift hf hAuto.1).measurable.enorm.pow_const (2 : ℕ)).lintegral_prod_right'
  have hL : Measurable L := hMass.mul (ENNReal.measurable_ofReal.comp (hTm.pow_const _))
  have hM : Measurable M := measurable_const.mul hL
  have hFin : ∫⁻ q, M q ∂dG < ∞ := by
    change (∫⁻ q, (c : ℝ≥0∞) * L q ∂dG) < ∞
    rw [lintegral_const_mul _ hL]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (weightedLocalMass_integral_lt_top rho hG hf hAuto.1 hCentre m hm hS)
  let b (q : Q) := Real.sqrt (M q).toReal
  have hb (q : Q) : 0 ≤ b q := Real.sqrt_nonneg _
  have hbLp : MemLp b 2 dG := by
    apply (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.measurable.comp hM.ennreal_toReal).aestronglyMeasurable).mpr
    refine (integrable_toReal_of_lintegral_ne_top hM.aemeasurable hFin.ne).congr ?_
    exact Eventually.of_forall fun q => by
      change (M q).toReal = ‖b q‖ ^ 2
      rw [Real.norm_of_nonneg (hb q), Real.sq_sqrt ENNReal.toReal_nonneg]
  refine ⟨b, hbLp, ?_⟩
  filter_upwards [ae_lt_top' hM.aemeasurable hFin.ne] with q hq w hw
  have hτ : 0 ≤ τ q := zero_le_one.trans (one_le_rationalLogHeight rho _)
  let v := adelicIteratedDirectionalValue hsmooth D f (rep q * w)
  have h₁ : ENNReal.ofReal ((‖v‖ * τ q ^ m) ^ 2) ≤ M q := by
    rw [mul_pow, ← pow_mul, mul_comm m 2, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    change ‖v‖ₑ ^ (2 : ℕ) * _ ≤ _
    unfold M L
    rw [← mul_assoc]
    exact mul_le_mul_left (hBound q w hw) _
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hτ _)) (hb q)).mp
  rw [show b q ^ 2 = (M q).toReal from Real.sq_sqrt ENNReal.toReal_nonneg]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono hq.ne h₁

include hG hK hAuto in
/-- A fixed tempered form has weighted `L²` majorants for its derivatives under
compact right translates. The exponent may be chosen separately for each word. -/
theorem normOneTemperedDerivativeMajorant (hρ : IsClosedSubgroup rho)
    (hTemp : HasUniformSiegelTemperedBound rho (fun _ : Unit => f))
    (D : List (smoothModel F d)) {W : Set A} (hW : IsCompact W) :
    ∃ (n : ℕ) (b : Q → ℝ), MemLp b 2 dG ∧
      ∀ᵐ q : Q ∂dG, ∀ w ∈ W, ‖adelicIteratedDirectionalValue hsmooth D f (rep q * w)‖ ≤ b q * τ q ^ n := by
  obtain ⟨S, c, hS, hBound⟩ := exists_localMass_derivative_bound rho hsmooth hcalc K hG hK f hAuto D hW
  have hf : Continuous f := hAuto.2.1.1
  obtain ⟨n, b, hb, hbd⟩ := normOneTemperedFamilyWeight rho (fun _ : Unit => f) hG hρ
    (fun _ => hf) (fun _ => hAuto.1) hTemp S hS
  let M := (c : ℝ≥0∞) * dA S
  have hM : M ≠ ∞ := (ENNReal.mul_lt_top ENNReal.coe_lt_top hS.measure_lt_top).ne
  let a := Real.sqrt M.toReal
  refine ⟨n, fun q => a * ‖b q‖, hb.norm.const_mul _, ?_⟩
  filter_upwards [hbd] with q hq w hw
  have hτ : 0 ≤ τ q := zero_le_one.trans (one_le_rationalLogHeight rho _)
  let v := adelicIteratedDirectionalValue hsmooth D f (rep q * w)
  let B := ‖b q‖ * τ q ^ n
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (pow_nonneg hτ _)
  have hs : ‖v‖ₑ ^ (2 : ℕ) ≤ M * ENNReal.ofReal (B ^ 2) := by
    have h' : ∫⁻ s in S, ‖f (rep q * s)‖ₑ ^ (2 : ℕ) ∂dA ≤ ENNReal.ofReal (B ^ 2) * dA S := by
      rw [← Measure.restrict_apply_univ S, ← lintegral_const]
      apply lintegral_mono_ae
      rw [ae_restrict_iff' hS.measurableSet]
      exact Eventually.of_forall fun s hs => by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
          ((hq () s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hτ _))) _)
    calc ‖v‖ₑ ^ (2 : ℕ) ≤ (c : ℝ≥0∞) * (ENNReal.ofReal (B ^ 2) * dA S) :=
          (hBound q w hw).trans (mul_le_mul_right h' _)
      _ = _ := by rw [mul_comm (ENNReal.ofReal _) (dA S), ← mul_assoc]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hs
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) hs
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  change ‖v‖ ≤ (a * ‖b q‖) * τ q ^ n
  rw [mul_assoc]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
  rw [mul_pow, show a ^ 2 = M.toReal from Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hreal

end Derivatives

end Langlands.Global
