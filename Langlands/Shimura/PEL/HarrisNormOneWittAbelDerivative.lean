import Langlands.Shimura.PEL.HarrisNormOneCoefficientMatrixDecay
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of the Harris radical integral -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped Classical TensorProduct InnerProductSpace NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "ρ" => ((r + 1 : ℕ) : ℝ)
local notation "B" => ℝ ⊗[ℚ] A
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "Par" => harrisRealIsotropicLineStabilizer D C (Nat.succ_pos r)
local notation "AP" => Multiplicative ℝ
local notation "M" => harrisRealNormalizedLevi D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "𝔫" => harrisRealWittPositive D C
local notation "NInc" => harrisNormOneWittUnipotentInclusion D C
local notation "LInc" => harrisNormOneWittLeviInclusion D C
local notation "S" => harrisNormOneWittSplit D C
local notation "expN" => harrisRealUnipotentExp D C
local notation "μN" => harrisRealUnipotentHaar D C

private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsModuleTopology ℝ B := ⟨rfl⟩
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B
private local instance : ContinuousSMul ℝ B := ModuleTopology.continuousSMul ℝ B
private local instance : ContinuousSMul ℝ (𝔫 : Type _) :=
  inferInstanceAs (ContinuousSMul ℝ (𝔫).toSubmodule)

private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩

theorem isInvInvariant_harrisRealUnipotentHaar : IsInvInvariant μN := by
  let : Module.Finite ℚ A := D.finite_rat
  let cN := harrisRealUnipotentCoordinates D C
  let ν := (μN).map cN
  let : ν.IsAddHaarMeasure := isAddHaarMeasure_map_harrisRealUnipotentCoordinates D C
  refine ⟨?_⟩
  apply cN.measurableEmbedding.map_injective
  have hc (Y : 𝔫) : cN (expN Y) = harrisRealWittCoordinates D C Y := by
    change harrisRealWittCoordinates D C ((expN).symm (expN Y)) = _
    rw [Homeomorph.symm_apply_apply]
  have hcomp : (⇑cN ∘ Inv.inv) = fun v => (-1 : ℝ) • cN v := by
    funext v
    obtain ⟨Y, rfl⟩ := (expN).surjective v
    change cN (expN Y)⁻¹ = (-1 : ℝ) • cN (expN Y)
    rw [← harrisRealUnipotentExp_neg, hc, hc, map_neg, neg_one_smul]
  change ((μN).map Inv.inv).map cN = ν
  rw [Measure.map_map cN.continuous.measurable continuous_inv.measurable, hcomp]
  change (μN).map ((fun x => (-1 : ℝ) • x) ∘ cN) = ν
  rw [← Measure.map_map (continuous_const_smul _).measurable cN.continuous.measurable,
    Measure.map_addHaar_smul ν (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

theorem isMulRightInvariant_harrisRealUnipotentHaar : IsMulRightInvariant μN := by
  let : Module.Finite ℚ A := D.finite_rat
  let : IsHaarMeasure μN := isHaarMeasure_harrisRealUnipotentHaar D C
  let : IsInvInvariant μN := isInvInvariant_harrisRealUnipotentHaar D C
  refine ⟨fun u₀ => ?_⟩
  have h := (Measure.measurePreserving_inv μN).comp
    ((measurePreserving_mul_left μN u₀⁻¹).comp (Measure.measurePreserving_inv μN))
  convert h.map_eq using 2
  funext v
  simp

private def radicalConjugation (q : Par) : N ≃ₜ* N := by
  let : Module.Finite ℚ A := D.finite_rat
  have hcont (p : Par) : Continuous (harrisRealUnipotentConj D C p) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  exact
    { toFun := harrisRealUnipotentConj D C q
      invFun := harrisRealUnipotentConj D C q⁻¹
      left_inv := harrisRealUnipotentConj_inv_apply D C q
      right_inv := fun v => by simpa only [inv_inv] using harrisRealUnipotentConj_inv_apply D C q⁻¹ v
      map_mul' := fun v z => Subtype.ext (by
        change q * (v.val * z.val) * q⁻¹ = (q * v.val * q⁻¹) * (q * z.val * q⁻¹)
        group)
      continuous_toFun := hcont q
      continuous_invFun := hcont q⁻¹ }

theorem exists_smul_map_harrisRealUnipotentConj (q : Par) :
    ∃ c : ℝ≥0, (μN).map (harrisRealUnipotentConj D C q) = c • μN := by
  let : Module.Finite ℚ A := D.finite_rat
  let : IsHaarMeasure μN := isHaarMeasure_harrisRealUnipotentHaar D C
  let cN := harrisRealUnipotentCoordinates D C
  let : LocallyCompactSpace N := cN.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology N := cN.secondCountableTopology
  let e := radicalConjugation D C q
  let : IsHaarMeasure ((μN).map e) := e.isHaarMeasure_map μN
  exact ⟨_, isMulLeftInvariant_eq_smul ((μN).map e) μN⟩

theorem continuous_harrisRealUnipotentConj (q : Par) :
    Continuous (harrisRealUnipotentConj D C q) :=
  (radicalConjugation D C q).continuous

private def radicalCurve (Y : 𝔫) (t : ℝ) : G₁ := NInc (expN (t • Y))

private theorem continuous_radicalCurve (Y : 𝔫) : Continuous (radicalCurve D C Y) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C).continuous.comp
    ((expN).continuous.comp (continuous_id.smul continuous_const))

private theorem radicalCurve_add (Y : 𝔫) (t s : ℝ) :
    radicalCurve D C Y (t + s) = radicalCurve D C Y t * radicalCurve D C Y s := by
  have h : ⁅t • Y, s • Y⁆ = 0 := by rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  simp only [radicalCurve, ← map_mul, ← harrisRealUnipotentExp_mul D C, h, smul_zero, add_zero, add_smul]

variable (P : RealRepresentation.{u,v,w,h} D C)
local notation "V" => P.finitePart.toSubmodule

/-- A forward matrix coefficient of two vectors in the Harris finite part. -/
def harrisNormOneCoefficient (y x : V) (g : G₁) : ℂ :=
  ⟪y.val, P.action g.val x.val⟫_ℂ

local notation "coef" => harrisNormOneCoefficient D C P

theorem continuous_harrisNormOneCoefficient (y x : V) : Continuous (coef y x) :=
  continuous_const.inner (P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))

private theorem hasDerivAt_coefficient_along_exp (y x : V) (Y : D.realLieAlgebra)
    (γ : ℝ → G₁) (hγ : ∀ t, (γ t).val = D.pointsExp C (t • Y)) (q : G₁) :
    HasDerivAt (fun t => coef y x (q * γ t))
      (coef y (P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) x) q) 0 := by
  let L := ((innerSL ℂ y.val).comp (P.action q.val)).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (P.differentiates Y x)
  convert h using 1
  · funext t
    change ⟪y.val, P.action (q.val * (γ t).val) x.val⟫_ℂ =
      ⟪y.val, P.action q.val (P.action (D.pointsExp C (t • Y)) x.val)⟫_ℂ
    rw [hγ, map_mul, mul_apply_eq_comp]
  · rfl

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (μ : Measure (normOne D.rationalInvolution)) [μ.IsHaarMeasure]
  (hP : P.IsDiscreteSeries μ)

include hχ hP in
theorem coefficient_radicalMajorants (y x : V) :
    HasHarrisNormOneWittRadicalMajorants D C (coef y x) := by
  obtain ⟨p, hp, M₀, hM₀, hdec⟩ := exists_harrisNormOneCoefficientMatrixPowerDecay D C P hχ μ hP y x
  exact radicalMajorants_of_matrixPowerDecay D C _ hp hM₀ hdec

include hχ hP in
theorem integrable_coefficient_radical_right (y x : V) (q : G₁) :
    Integrable (fun u₀ : N => coef y x (NInc u₀ * q)) μN := by
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨B₀, hB₀, hle⟩ := coefficient_radicalMajorants D C P hχ μ hP y x
    {1} {q} isCompact_singleton isCompact_singleton
  have hcont := (continuous_harrisNormOneCoefficient D C P y x).comp
    ((isClosedEmbedding_harrisNormOneWittUnipotentInclusion D C).continuous.mul
      (continuous_const (y := q)))
  exact hB₀.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u₀ => by
    simpa only [one_mul] using hle 1 (mem_singleton _) q (mem_singleton _) u₀)

include hχ hP in
private theorem hasDerivAt_integral_coefficient_exp (y x : V) (Y : D.realLieAlgebra)
    (γ : ℝ → G₁) (hγ : ∀ t, (γ t).val = D.pointsExp C (t • Y))
    (hcγ : Continuous γ) (hadd : ∀ a b, γ (a + b) = γ a * γ b) (q : G₁) (t : ℝ) :
    HasDerivAt (fun s => ∫ u₀ : N, coef y x (NInc u₀ * q * γ s) ∂μN)
      (∫ u₀ : N, coef y (P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) x) (NInc u₀ * q * γ t) ∂μN) t := by
  let : Module.Finite ℚ A := D.finite_rat
  let x' := P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) x
  let U := Ioo (t - 1) (t + 1)
  have hU : U ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  let R := (fun s => q * γ s) '' Icc (t - 1) (t + 1)
  have hR : IsCompact R := isCompact_Icc.image (continuous_const.mul hcγ)
  obtain ⟨B₀, hB₀, hB⟩ := coefficient_radicalMajorants D C P hχ μ hP y x'
    {1} R isCompact_singleton hR
  let f (s : ℝ) (u₀ : N) := coef y x (NInc u₀ * q * γ s)
  let f' (s : ℝ) (u₀ : N) := coef y x' (NInc u₀ * q * γ s)
  have hint (s : ℝ) (z : V) : Integrable (fun u₀ : N => coef y z (NInc u₀ * q * γ s)) μN := by
    simpa only [mul_assoc] using integrable_coefficient_radical_right D C P hχ μ hP y z (q * γ s)
  have hd (s : ℝ) (u₀ : N) : HasDerivAt (fun a => f a u₀) (f' s u₀) s := by
    have h := (hasDerivAt_coefficient_along_exp D C P y x Y γ hγ (NInc u₀ * q * γ s))
    rw [← sub_self s] at h
    have hs : HasDerivAt (fun a : ℝ => a - s) 1 s := (hasDerivAt_id s).sub_const s
    have h' := HasDerivAt.scomp (h := fun a : ℝ => a - s) s h hs
    convert h' using 1
    · funext a
      change coef y x (NInc u₀ * q * γ a) =
        coef y x (NInc u₀ * q * γ s * γ (a - s))
      rw [mul_assoc (NInc u₀ * q), ← hadd, show s + (a - s) = a by ring]
    · simp [f', x']
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μN) (F := f) (F' := f')
    (bound := B₀) hU (Filter.Eventually.of_forall fun s => (hint s x).aestronglyMeasurable)
    (hint t x) (hint t x').aestronglyMeasurable
    (Filter.Eventually.of_forall fun u₀ s hs => by
      have hq : q * γ s ∈ R := ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
      simpa only [f', one_mul, ← mul_assoc] using hB 1 (mem_singleton _) (q * γ s) hq u₀)
    hB₀ (Filter.Eventually.of_forall fun u₀ s _ => hd s u₀)).2

include hχ hP in
theorem integral_coefficient_radical_kills_lie (y x : V) (Y : 𝔫) (l : AP × M) :
    (∫ u₀ : N, coef y (P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y.val) x) (NInc u₀ * LInc l) ∂μN) = 0 := by
  let : Module.Finite ℚ A := D.finite_rat
  let : IsMulRightInvariant μN := isMulRightInvariant_harrisRealUnipotentHaar D C
  let q := harrisRealLeviSplit D C l.1 * l.2.val
  let γ := radicalCurve D C Y
  have hγ (t : ℝ) : (γ t).val = D.pointsExp C (t • Y.val) := rfl
  have hγ₀ : γ 0 = 1 := by simp [γ, radicalCurve]
  have hconst (t : ℝ) :
      (∫ u₀ : N, coef y x (NInc u₀ * LInc l * γ t) ∂μN) =
        (∫ u₀ : N, coef y x (NInc u₀ * LInc l) ∂μN) := by
    let v := harrisRealUnipotentConj D C q (expN (t • Y))
    have hv (u₀ : N) : NInc u₀ * LInc l * γ t = NInc (u₀ * v) * LInc l := by
      apply Subtype.ext
      rw [map_mul]
      change (u₀.val : G) * (LInc l).val * (expN (t • Y)).val =
        ((u₀.val : G) * (v.val : G)) * (LInc l).val
      rw [harrisNormOneWittLeviInclusion_val]
      change (u₀.val : G) * (q : G) * (expN (t • Y)).val =
        ((u₀.val : G) * ((q : G) * (expN (t • Y)).val * (q : G)⁻¹)) * (q : G)
      group
    simpa only [hv] using integral_mul_right_eq_self (μ := μN)
      (fun u₀ : N => coef y x (NInc u₀ * LInc l)) v
  have hd := hasDerivAt_integral_coefficient_exp D C P hχ μ hP y x Y.val γ hγ
    (continuous_radicalCurve D C Y) (radicalCurve_add D C Y) (LInc l) 0
  simp only [hγ₀, mul_one] at hd
  rw [funext hconst] at hd
  exact hd.unique (hasDerivAt_const _ _)

include hχ hP in
theorem hasDerivAt_integral_coefficient_split (y x : V) (m : M) (t : ℝ) :
    HasDerivAt (fun s => ∫ u₀ : N, coef y x (NInc u₀ * LInc (Multiplicative.ofAdd s, m)) ∂μN)
      (∫ u₀ : N, coef y (P.lie ((1 : ℂ) ⊗ₜ[ℝ] harrisRealSplitGenerator D C) x)
        (NInc u₀ * LInc (Multiplicative.ofAdd t, m)) ∂μN) t := by
  have h (s : ℝ) : LInc (Multiplicative.ofAdd s, m) = LInc (1, m) * S s := by
    rw [harrisNormOneWittSplit, ← map_mul]
    simp
  simpa only [h, ← mul_assoc] using
    hasDerivAt_integral_coefficient_exp D C P hχ μ hP y x (harrisRealSplitGenerator D C) S
      (harrisNormOneWittSplit_val D C) (continuous_harrisNormOneWittSplit D C)
        (harrisNormOneWittSplit_add D C) (LInc (1, m)) t

end Langlands.Shimura.KottwitzReal
