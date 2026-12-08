import Langlands.Analysis.TwoSidedLinearEquation
import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction
import Langlands.Shimura.PEL.HarrisNormOneWittAbelDerivative

/-! # The Selberg principle for Harris discrete-series coefficients -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Filter
open Langlands.Analysis Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Algebra.RankOneMatrix Langlands.Algebra.UniversalEnveloping
open UniversalEnvelopingAlgebra (lift lift_ι_apply)
open scoped Classical TensorProduct InnerProductSpace Topology NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]

section WittRank

variable {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  (P : RealRepresentation.{u,v,w,h} D C)

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "ρ" => ((r + 1 : ℕ) : ℝ)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "B" => ℝ ⊗[ℚ] A
local notation "I" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "Par" => harrisRealIsotropicLineStabilizer D C (Nat.succ_pos r)
local notation "AP" => Multiplicative ℝ
local notation "M" => harrisRealNormalizedLevi D C
local notation "K" => harrisNormOneCompact D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "𝔫" => harrisRealWittPositive D C
local notation "NInc" => harrisNormOneWittUnipotentInclusion D C
local notation "LInc" => harrisNormOneWittLeviInclusion D C
local notation "S" => harrisNormOneWittSplit D C
local notation "μN" => harrisRealUnipotentHaar D C
local notation "V" => P.finitePart.toSubmodule
local notation "coef" => harrisNormOneCoefficient D C P
local notation "πW" => P.lie.comp (D.harrisActualWittLie C)
local notation "WMat" => harrisRealWittEvaluation D C
local notation "U" => positiveCoinvariantSpan (πW)

private local instance : Fintype I := Fintype.ofFinite I
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (μ : Measure (normOne D.rationalInvolution)) [μ.IsHaarMeasure] (hP : P.IsDiscreteSeries μ)

private theorem wittLevi_split_mul (t : ℝ) (m : M) :
    LInc (Multiplicative.ofAdd t, m) = S t * LInc (1, m) := by
  rw [harrisNormOneWittSplit, ← map_mul]
  simp

include hχ hP in
private theorem integrable_coefficient_at_wittLevi (y x : V) (l : AP × M) :
    Integrable (fun n : N => coef y x (NInc n * LInc l)) μN :=
  integrable_coefficient_radical_right D C P hχ μ hP y x (LInc l)

include hχ hP in
private def normalizedRadicalIntegral (y : V) (m : M) : V →ₗ[ℂ] (ℝ → ℂ) where
  toFun x t := (Real.exp (-ρ * t) : ℂ) * ∫ n : N,
    coef y x (NInc n * LInc (Multiplicative.ofAdd t, m)) ∂μN
  map_add' x x' := by
    funext t
    have h (g : G₁) : coef y (x + x') g = coef y x g + coef y x' g := by
      simp [harrisNormOneCoefficient]
    simp only [h, Pi.add_apply]
    rw [integral_add
      (integrable_coefficient_at_wittLevi D C P hχ μ hP y x _)
      (integrable_coefficient_at_wittLevi D C P hχ μ hP y x' _), mul_add]
  map_smul' c x := by
    funext t
    have h (g : G₁) : coef y (c • x) g = c * coef y x g := by
      simp [harrisNormOneCoefficient]
    simp only [h, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring

local notation "JInt" => normalizedRadicalIntegral D C P hχ μ hP

include hχ hP in
private theorem hasDerivAt_normalizedRadicalIntegral (y x : V) (m : M) (t : ℝ) :
    HasDerivAt (JInt y m x)
      (JInt y m ((πW (splitElement a b) - (ρ : ℂ) • 1) x) t) t := by
  have he : HasDerivAt (fun s : ℝ => (Real.exp (-ρ * s) : ℂ))
      (-(ρ : ℂ) * (Real.exp (-ρ * t) : ℂ)) t := by
    have hd := (Real.hasDerivAt_exp (-ρ * t)).comp t ((hasDerivAt_id t).const_mul (-ρ))
    simpa only [Function.comp_apply, id_eq, mul_one, Complex.ofReal_mul,
      Complex.ofReal_neg, mul_comm] using hd.ofReal_comp
  have hi := hasDerivAt_integral_coefficient_split D C P hχ μ hP y x m t
  have h := he.mul hi
  have hd : P.lie ((1 : ℂ) ⊗ₜ[ℝ] harrisRealSplitGenerator D C) x = πW (splitElement a b) x := by
    rw [harrisRealSplitGenerator_complex D C]
    rfl
  rw [hd] at h
  change HasDerivAt (fun s => (Real.exp (-ρ * s) : ℂ) *
    ∫ n : N, coef y x (NInc n * LInc (Multiplicative.ofAdd s, m)) ∂μN) _ t
  convert h using 1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
    map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [normalizedRadicalIntegral, LinearMap.coe_mk, AddHom.coe_mk]
  ring

include hχ hP in
private theorem normalizedRadicalIntegral_kills_positive (y : V) (m : M) :
    U ≤ (JInt y m).ker := by
  refine iSup_le fun T => ?_
  rintro _ ⟨x, rfl⟩
  change JInt y m (πW (T : Mat) x) = 0
  obtain ⟨Y, Z, hYZ⟩ := exists_harrisRealWittPositive_complex_pair D C T.val T.property
  have hreal (Y : 𝔫) : JInt y m (πW (WMat (Y.val : B)) x) = 0 := by
    funext t
    change (Real.exp (-ρ * t) : ℂ) * (∫ n : N,
      coef y (P.lie (D.harrisActualWittLie C (WMat (Y.val : B))) x)
        (NInc n * LInc (Multiplicative.ofAdd t, m)) ∂μN) = 0
    rw [← harrisRealWittPositive_complex D C Y,
      integral_coefficient_radical_kills_lie D C P hχ μ hP y x Y, mul_zero]
  rw [hYZ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hreal, smul_zero, zero_add]

include hχ hP in
private theorem normalizedRadicalIntegral_limits (y x : V) (m : M) :
    Tendsto (JInt y m x) atTop (𝓝 0) ∧ Tendsto (JInt y m x) atBot (𝓝 0) := by
  obtain ⟨p, hp, M₀, hM₀, hdec⟩ := exists_harrisNormOneCoefficientMatrixPowerDecay D C P hχ μ hP y x
  obtain ⟨L, hL, htail⟩ := exists_normalized_radicalIntegral_bound_of_matrixPowerDecay D C
    (coef y x) (continuous_harrisNormOneCoefficient D C P y x) hp hM₀ hdec (LInc (1, m))
  have hb (t : ℝ) : ‖JInt y m x t‖ ≤ L * Real.exp (-(p - ρ) * |t|) := by
    simpa only [normalizedRadicalIntegral, LinearMap.coe_mk, AddHom.coe_mk,
      wittLevi_split_mul D C, mul_assoc] using (htail t).2
  have hn : -(p - ρ) < 0 := neg_neg_of_pos (sub_pos.mpr hp)
  have hlim (f : Filter ℝ) (hf : Tendsto abs f atTop) : Tendsto (JInt y m x) f (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp (hf.const_mul_atTop_of_neg hn)
    have he' : Tendsto (fun t : ℝ => L * Real.exp (-(p - ρ) * |t|)) f (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using he.const_mul L
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he'
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hb)
  exact ⟨hlim atTop tendsto_abs_atTop_atTop, hlim atBot tendsto_abs_atBot_atTop⟩

private theorem compactWitt_preserves_orbit (x : V)
    (T : Mat) (hT : T ∈ compact a b)
    (v : V) (hv : v ∈ (orbitSubrepresentation P.compactAction x).toSubmodule) :
    πW T v ∈ (orbitSubrepresentation P.compactAction x).toSubmodule := by
  let F₀ := orbitSubrepresentation P.compactAction x
  let φ := D.complexLieChartEquiv C
  let π := P.lie.comp φ.symm.toLieHom
  let V₀ := F₀.toSubmodule.comap ((LinearMap.applyₗ (R := ℂ) v).comp π.toLinearMap)
  have hK : (harrisPair (r + 2) I d₀).kAlgebra.toSubmodule ≤ V₀ := by
    have hcomp : (harrisPair (r + 2) I d₀).IsCompatible := harrisPair_isCompatible
    rw [← hcomp.span_tangent, Submodule.span_le]
    rintro Y ⟨γ, hγ⟩
    change π Y v ∈ F₀.toSubmodule
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ℓ hℓ
    have hD := P.isGKModule.2.2.1 (fun t => (D.archimedeanCentralizerChartEquiv C).symm (γ t))
      (φ.symm Y) (D.archimedeanPair_tangent_of_matrix_tangent C hγ) v ℓ
    have hzero :
        (fun t => ℓ (P.compactAction ((D.archimedeanCentralizerChartEquiv C).symm (γ t)) v)) =
          fun _ => 0 :=
      funext fun t => (Submodule.mem_dualAnnihilator ℓ).mp hℓ _
        (F₀.apply_mem_toSubmodule _ hv)
    rw [hzero] at hD
    exact hD.unique (hasDerivAt_const 0 0)
  exact hK ((harrisWittLie_mem_kAlgebra d₀ r T).mpr hT)

set_option maxHeartbeats 1000000 in
include hχ hP in
private theorem normalizedRadicalIntegral_eq_zero (y x : V) (m : M) :
    JInt y m x = 0 := by
  let F₀ := (orbitSubrepresentation P.compactAction x).toSubmodule
  let : FiniteDimensional ℂ F₀ := P.isGKModule.1 x
  have hx : x ∈ F₀ := self_mem_orbitSpan P.compactAction x
  obtain ⟨c, hc⟩ := harrisFinitePartInfinitesimalCharacter D C χ P hχ
    (D.harrisActualWittCasimir C).val (D.harrisActualWittCasimir C).property
  have hLift : lift ℂ (πW) = (lift ℂ P.lie).comp (D.harrisActualWittEnveloping C) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext Y v
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      D.harrisActualWittEnveloping_generator, lift_ι_apply]
  have hC : lift ℂ (πW) (traceSquare (r + 2)) = c • 1 := by
    rw [hLift, AlgHom.comp_apply, ← D.harrisActualWittCasimir_val C]
    exact hc.trans (Algebra.algebraMap_eq_smul_one _)
  let Q₀ := harrisWittSplitSubmodule (πW) F₀
  have hS := mapsTo_positiveCoinvariantSplit_harrisWittSplitSubmodule (πW) F₀
    (fun T hT v hv => compactWitt_preserves_orbit D C P x T hT v hv) c hC
  let A₀ : Module.End ℂ V := πW (splitElement a b) - (ρ : ℂ) • 1
  let q₀ := (U).mkQ
  let T₀ : Module.End ℂ (V ⧸ U) := positiveCoinvariantSplit (πW) - (ρ : ℂ) • 1
  have hAT (z : V) : q₀ (A₀ z) = T₀ (q₀ z) := by
    simp only [q₀, A₀, T₀, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, positiveCoinvariantSplit_mkQ]
  have hT (z : V ⧸ U) (hz : z ∈ Q₀) : T₀ z ∈ Q₀ :=
    Q₀.sub_mem (hS hz) (Q₀.smul_mem _ hz)
  let V₀ := Q₀.comap q₀
  let A' : Module.End ℂ V₀ := A₀.restrict fun z hz => by
    change q₀ z ∈ Q₀ at hz
    change q₀ (A₀ z) ∈ Q₀
    rw [hAT]
    exact hT _ hz
  let T' : Module.End ℂ Q₀ := T₀.restrict hT
  let q' : V₀ →ₗ[ℂ] Q₀ := q₀.restrict fun _ hz => hz
  have hq : Function.Surjective q' := by
    intro z
    obtain ⟨v, hv⟩ := (U).mkQ_surjective z.val
    have hv₀ : v ∈ V₀ := by
      change (U).mkQ v ∈ Q₀
      rw [hv]
      exact z.property
    exact ⟨⟨v, hv₀⟩, Subtype.ext hv⟩
  let w' := (JInt y m).comp V₀.subtype
  have hx₀ : x ∈ V₀ := mem_harrisWittSplitSubmodule_of_mem (πW) F₀ hx
  apply eq_zero_of_twoSidedLimits_of_finiteDimensional_quotient w' A' q' T' hq
    (fun z => Subtype.ext (hAT z.val)) _ (fun z => hasDerivAt_normalizedRadicalIntegral D C P hχ μ hP y z.val m)
    (fun z => normalizedRadicalIntegral_limits D C P hχ μ hP y z.val m) ⟨x, hx₀⟩
  intro z hz
  exact normalizedRadicalIntegral_kills_positive D C P hχ μ hP y m
    ((Submodule.Quotient.mk_eq_zero U).mp (congrArg Subtype.val hz))

include hχ hP in
private theorem integral_coefficient_radical_at_Levi_eq_zero (y x : V) (l : AP × M) :
    (∫ n : N, coef y x (NInc n * LInc l) ∂μN) = 0 := by
  rcases l with ⟨t, m⟩
  have h := congrFun (normalizedRadicalIntegral_eq_zero D C P hχ μ hP y x m) t.toAdd
  change (Real.exp (-ρ * t.toAdd) : ℂ) * (∫ n : N, coef y x (NInc n * LInc (t, m)) ∂μN) = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

include hχ hP in
private theorem wittConstantTerm_coefficient_eq_zero (y x : V) (l : AP × M) (k : K) :
    harrisNormOneWittConstantTerm D C (coef y x) l k = 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  let kc : D.archimedeanCentralizer C := ⟨k.val.val, k.property⟩
  let y' := P.compactAction kc y
  let x' := P.compactAction kc x
  have hk (g : G₁) : coef y x (k.val⁻¹ * g * k.val) = coef y' x' g := by
    have h := hP.1 k.val y.val (P.action (k.val⁻¹ * g * k.val).val x.val)
    change ⟪y'.val, P.action k.val.val (P.action (k.val⁻¹ * g * k.val).val x.val)⟫_ℂ = _ at h
    rw [← mul_apply_eq_comp, ← map_mul, ← Subgroup.coe_mul,
      show k.val * (k.val⁻¹ * g * k.val) = g * k.val by simp [mul_assoc],
      Subgroup.coe_mul, map_mul, mul_apply_eq_comp] at h
    exact h.symm
  let q := harrisRealLeviSplit D C l.1 * l.2.val
  let T := harrisRealUnipotentConj D C q
  have hg (n : N) : LInc l * NInc n = NInc (T n) * LInc l := by
    apply Subtype.ext
    change (LInc l).val * (n.val : G) = ((T n).val : G) * (LInc l).val
    rw [harrisNormOneWittLeviInclusion_val]
    change (q : G) * (n.val : G) = ((q : G) * (n.val : G) * (q : G)⁻¹) * (q : G)
    group
  obtain ⟨c, hc⟩ := exists_smul_map_harrisRealUnipotentConj D C q
  let f (n : N) := coef y' x' (NInc n * LInc l)
  have hf : Continuous f := (continuous_harrisNormOneCoefficient D C P y' x').comp
    ((isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C).continuous.mul continuous_const)
  simp only [harrisNormOneWittConstantTerm, hk, hg]
  change ∫ n, f (T n) ∂μN = 0
  rw [← integral_map (continuous_harrisRealUnipotentConj D C q).measurable.aemeasurable
      hf.aestronglyMeasurable, hc, integral_smul_nnreal_measure]
  change _ • (∫ n, coef y' x' (NInc n * LInc l) ∂μN) = 0
  rw [integral_coefficient_radical_at_Levi_eq_zero D C P hχ μ hP, smul_zero]

include hχ hP in
private theorem inverseCoefficient_radical_data (x : V) (d : ℝ) :
    let f (g : G₁) := (d : ℂ) * coef x x g⁻¹
    Continuous f ∧ HasHarrisNormOneWittRadicalMajorants D C f ∧
      ∀ l k, harrisNormOneWittConstantTerm D C f l k = 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  have hstar (g : G₁) : coef x x g⁻¹ = star (coef x x g) := by
    change ⟪x.val, P.action g.val⁻¹ x.val⟫_ℂ = (starRingEnd ℂ) ⟪x.val, P.action g.val x.val⟫_ℂ
    rw [inner_conj_symm]
    have h := hP.1 g x.val (P.action g.val⁻¹ x.val)
    simpa only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self] using h.symm
  let f (g : G₁) := (d : ℂ) * coef x x g⁻¹
  have hf : Continuous f :=
    continuous_const.mul ((continuous_harrisNormOneCoefficient D C P x x).comp continuous_inv)
  obtain ⟨p, hp, L, hL, hdec⟩ := exists_harrisNormOneCoefficientMatrixPowerDecay D C P hχ μ hP x x
  have hdec' (g : G₁) : ‖f g‖ ≤ (‖(d : ℂ)‖ * L) * harrisNormOneMatrixSize D C g ^ (-p) := by
    change ‖(d : ℂ) * coef x x g⁻¹‖ ≤ _
    rw [norm_mul, hstar, norm_star, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdec g) (norm_nonneg _)
  refine ⟨hf, radicalMajorants_of_matrixPowerDecay D C f hp (by positivity) hdec', fun l k => ?_⟩
  simp only [harrisNormOneWittConstantTerm, hstar, integral_const_mul]
  change (d : ℂ) * (∫ n : N, (starRingEnd ℂ) (coef x x (k.val⁻¹ * (LInc l * NInc n) * k.val)) ∂μN) = 0
  rw [integral_conj]
  change (d : ℂ) * (starRingEnd ℂ) (harrisNormOneWittConstantTerm D C (coef x x) l k) = 0
  rw [wittConstantTerm_coefficient_eq_zero D C P hχ μ hP x x l k, map_zero, mul_zero]

end WittRank

variable {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- Every regular nonelliptic orbital integral of the normalized Harris
discrete-series inverse coefficient converges absolutely and vanishes. -/
theorem harrisNormOneCoefficientNonEllipticVanishing :
    HarrisNormOneCoefficientNonEllipticVanishingStatement.{u,v,w,h} D C := by
  have hn := D.rank_gt_one
  obtain ⟨r, hr⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by omega⟩
  subst n
  intro χ μ hμ P x d hP hχ _ f γ hγ he c O
  let : Module.Finite ℚ A := D.finite_rat
  let : μ.IsHaarMeasure := hμ
  obtain ⟨hf, hdom, hvan⟩ := inverseCoefficient_radical_data D C P hχ μ hP x d
  exact orbitalValues_of_harrisNormOneWittConstantTerms D C _ hf hdom hvan γ hγ he c O

end Langlands.Shimura.KottwitzReal
