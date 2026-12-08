import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicCompactAction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSmoothLevelL2
import Langlands.Shimura.LevelHeckeRelativeCohomology
import Mathlib.Analysis.Calculus.MeanValue

/-! # The real actions on the smooth level Hilbert realization -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open NumberField MeasureTheory Set Filter
open Langlands.Archimedean Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct Topology

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem hasDerivAt_continuousOrbit {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    (f d : ℝ → C(Q, ℂ)) (hd : ContinuousAt d 0)
    (h : ∀ t q, HasDerivAt (fun s => f s q) (d t q) t) :
    HasDerivAt f (d 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hde⟩ := Metric.eventually_nhds_iff.mp
    (hd.eventually (Metric.ball_mem_nhds (d 0) hε))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [zero_add]
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg t))).mpr fun q => ?_
  let u : ℝ → ℂ := (fun s => f s q) - (fun s : ℝ => s • d 0 q)
  have hu (s : ℝ) : HasDerivAt u (d s q - d 0 q) s := by
    simpa only [u, one_smul] using (h s q).sub ((hasDerivAt_id' s).smul_const (d 0 q))
  have hb (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖d s q - d 0 q‖ ≤ ε := by
    have hst : dist s 0 ≤ dist t 0 := by
      simpa only [Real.dist_eq, sub_zero] using abs_sub_left_of_mem_uIcc hs
    have hds : ‖d s - d 0‖ < ε := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hde (hst.trans_lt (Metric.mem_ball.mp ht))
    exact ((d s - d 0).norm_coe_le_norm q).trans hds.le
  simpa only [u, Pi.sub_apply, zero_smul, sub_zero, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    sub_right_comm] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u) (f' := fun s => d s q - d 0 q) (s := uIcc 0 t) (x := 0) (y := t)
      (fun s _ => (hu s).hasDerivWithinAt) hb (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)))

local notation "σ" => D.rationalInvolution
local notation "Gℝ" => D.rationalInvolution.Points ℝ
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)
local notation "z" => D.positiveRealScalarStabilizer C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Forms" => D.rationalCharacterFunctions C z χ₊
local notation "πf" => D.rationalCharacterFiniteAction C z χ₊
local notation "Level" => Langlands.fixedVectors (R := ℂ) (V := Forms) πf J.toSubgroup
local notation "K∞" => D.archimedeanCentralizer C
local notation "τ" => Langlands.QuotientIntegration.rightTranslate Λ

/-- The stabilizer action on the fixed-character smooth level space. -/
abbrev smoothLevelCompactAction : Representation ℂ K∞ Level :=
  fixedLevelGroupAction J.toSubgroup
    (D.rationalCharacterKAction C z χ₊ (D.positiveRealScalarStabilizer_commute C))
    (D.rationalCharacterFiniteAction_commute_k C z χ₊ (D.positiveRealScalarStabilizer_commute C))

/-- The smooth right differential on the fixed-character level space. -/
abbrev smoothLevelLieAction (x : D.complexLieAlgebra) : Module.End ℂ Level := by
  let S := D.rationalCharacterLieAction C z χ₊ (D.positiveRealScalarStabilizer_ad C) x
  refine (S.comp (Level).subtype).codRestrict Level (fun φ => ?_)
  intro k
  have h := congrArg (fun T : Module.End ℂ Forms => T φ.val)
    (D.rationalCharacterFiniteAction_commute_lie C z χ₊ (D.positiveRealScalarStabilizer_ad C) k.val x)
  change πf k.val (S φ.val) = S (πf k.val φ.val) at h
  have hfix : πf k.val φ.val = φ.val := φ.prop k
  exact h.trans (congrArg S hfix)

local notation "Kact" => smoothLevelCompactAction D C χ J
local notation "lie(" X ")" => smoothLevelLieAction D C χ J ((1 : ℂ) ⊗ₜ[ℝ] X)
local notation "c(" g ")" => ((χ (scalarCentral σ (scale σ g)))⁻¹ : ℂˣ).val
local notation "ζ(" g ")" => ((normalized σ g, 1) : H)

/-- The real orbit of a smooth level vector, represented by continuous quotient functions. -/
def smoothLevelContinuousOrbit (g : Gℝ) (φ : Level) : C(Q, ℂ) :=
  c(g) • (smoothLevelContinuousQuotient D C χ J hJ φ).comp
    ⟨τ ζ(g), Langlands.Global.LeftCosetSpace.continuous_rightTranslate Λ ζ(g)⟩

private theorem smoothLevelContinuousOrbit_apply (g : Gℝ) (φ : Level) (a : H) :
    smoothLevelContinuousOrbit D C χ J hJ g φ (Quotient.mk _ a) =
      ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val * φ.1.1.1 (a.1.val * g, a.2) := by
  let b : H := (a.1 * normalized σ g, a.2)
  let ag : H := ζ(g)
  have hab : a * ag = b := Prod.ext rfl (mul_one _)
  have hn0 := normalized_scalarPoint_mul_normOne σ 1 a.1
  change normalized σ (scalarPoint σ 1 * a.1.val) = a.1 at hn0
  rw [map_one, one_mul] at hn0
  have hn : normalized σ (a.1.val * g) = b.1 :=
    (map_mul (normalizedHom σ) _ _).trans (congrArg (· * normalized σ g) hn0)
  have hs : scale σ (a.1.val * g) = scale σ g := by rw [scale_mul, scale_normOne, one_mul]
  have hf := congrFun (adelicFunctionOfQuotient_smoothCharacterQuotient D C χ φ.val)
    (a.1.val * g, a.2)
  rw [adelicFunctionOfQuotient, D.normalizedAdelicProjection_apply, inverseAdelicScaleCharacter_apply,
    Units.val_mul, hs, hn] at hf
  change c(g) * smoothCharacterQuotient D C χ φ.val (τ ag (Quotient.mk _ a)) = _
  rw [rightTranslate_mk Λ ag a, hab]
  let t : ℂ := finiteScaleCharacter σ χ a.2
  let v : ℂ := smoothCharacterQuotient D C χ φ.val (Quotient.mk _ b)
  change c(g) * t * v = φ.1.1.1 (a.1.val * g, a.2) at hf
  change c(g) * v = ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val * φ.1.1.1 (a.1.val * g, a.2)
  rw [← hf, show ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val = t⁻¹ from Units.val_inv_eq_inv_val _]
  have ht : t ≠ 0 := (finiteScaleCharacter σ χ a.2).ne_zero
  calc
    c(g) * v = c(g) * (t⁻¹ * t) * v := by rw [inv_mul_cancel₀ ht, mul_one]
    _ = _ := by ring

private theorem continuous_smoothLevelContinuousOrbit (hχ : Continuous χ) (φ : Level) :
    Continuous (fun g : Gℝ => smoothLevelContinuousOrbit D C χ J hJ g φ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hs : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  have hc : Continuous (fun g : Gℝ => c(g)) :=
    Units.continuous_val.comp (continuous_inv.comp (hχ.comp (hs.comp (continuous_scale σ))))
  let Z : Gℝ → H := fun g => ζ(g)
  have hz : Continuous Z :=
    (continuous_normalized σ).prodMk (continuous_const : Continuous (fun _ : Gℝ => (1 : Gf)))
  let u : Gℝ × Q → H × Q := fun p => (Z p.1, p.2)
  have hu : Continuous u := (hz.comp continuous_fst).prodMk continuous_snd
  have htranslate := (continuous_rightTranslate_uncurry Λ).comp hu
  change Continuous (fun p : Gℝ × Q => c(p.1) *
    (smoothLevelContinuousQuotient D C χ J hJ φ) (τ (Z p.1) p.2))
  exact (hc.comp continuous_fst).mul
    ((smoothLevelContinuousQuotient D C χ J hJ φ).continuous.comp htranslate)

private theorem smoothLevelContinuousOrbit_one (φ : Level) :
    smoothLevelContinuousOrbit D C χ J hJ 1 φ = smoothLevelContinuousQuotient D C χ J hJ φ := by
  ext q
  induction q using Quotient.inductionOn with
  | h a =>
    rw [smoothLevelContinuousOrbit_apply, mul_one]
    exact (smoothCharacterQuotient_mk D C χ φ.val a).symm

omit [Module.Finite ℚ A] in
private theorem hasDerivAt_smoothLevelPointsExp (φ : Level) (a : D.AdelicPoints)
    (X : D.realLieAlgebra) :
    HasDerivAt (fun t : ℝ => φ.1.1.1 (a.1 * D.pointsExp C (t • X), a.2))
      ((lie(X) φ).1.1.1 a) 0 := by
  let f := D.rationalToSmooth φ.1.1
  obtain ⟨Ω, Fm, hΩ, ha, hFm, hloc⟩ := D.smoothFunctions_isSmoothIn f a.2 a.1
  have hd := CentralSimpleUnitaryData.hasDerivAt_of_localModel (C := C) hΩ hFm hloc X ha
  change HasDerivAt (fun t : ℝ => f.val (a.1 * D.pointsExp C (t • X), a.2))
    ((D.rationalToSmooth (D.rationalLie C ((1 : ℂ) ⊗ₜ[ℝ] X) φ.1.1)).val a) 0
  rw [D.rationalToSmooth_rationalLie, D.smoothLie_tmul, one_smul, D.smoothDerivative_apply_coe,
    D.rightDerivative_eq_of_localModel hΩ hFm hloc X ha]
  exact hd

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution))) [IsFiniteMeasure ν]
  (hν : ∀ a : QuotientPoints D.rationalInvolution,
    MeasurePreserving (Langlands.QuotientIntegration.rightTranslate (rationalSubgroup D.rationalInvolution) a) ν ν)

local notation "V" => Lp ℂ 2 ν
local notation "T" => (ContinuousMap.toLp 2 ν ℂ : C(Q, ℂ) →L[ℂ] V)
local notation "π" => quotientRightRegular Λ ν hν
local notation "ρ" => extendNormOneAction σ χ⁻¹ ((π).comp (MonoidHom.inl G₁ Gf))
local notation "j" => smoothLevelL2 D C χ J hJ ν

private theorem smoothLevelContinuousOrbit_toLp (g : Gℝ) (φ : Level) :
    T (smoothLevelContinuousOrbit D C χ J hJ g φ) = ρ g (j φ) := by
  let v := j φ
  let vg := π ζ(g) v
  change T (smoothLevelContinuousOrbit D C χ J hJ g φ) = c(g) • vg
  have hv := (hν ζ(g)).quasiMeasurePreserving.ae_eq_comp (smoothLevelL2_coeFn D C χ J hJ ν φ)
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) ν
    (smoothLevelContinuousOrbit D C χ J hJ g φ),
    hv, quotientRightRegular_coeFn Λ ν hν ζ(g) v, Lp.coeFn_smul c(g) vg] with q hf hq hw hc
  rw [hf, hc]
  exact congrArg (c(g) * ·) (hw.trans hq).symm

/-- Differentiating the real exponential orbit of a smooth level vector in \(L^2\)
gives the image of its right Lie derivative. -/
theorem hasDerivAt_smoothLevelL2 (hχ : Continuous χ) (X : D.realLieAlgebra) (φ : Level) :
    HasDerivAt (fun t : ℝ => ρ (D.pointsExp C (t • X)) (j φ)) (j (lie(X) φ)) 0 := by
  let g (t : ℝ) := D.pointsExp C (t • X)
  let F (f : Level) (t : ℝ) := smoothLevelContinuousOrbit D C χ J hJ (g t) f
  have hF (f : Level) : Continuous (F f) :=
    (continuous_smoothLevelContinuousOrbit D C χ J hJ hχ f).comp (continuous_pointsExp_smul D C X)
  have hderiv (t : ℝ) (q : Q) : HasDerivAt (fun s => F φ s q) (F (lie(X) φ) t q) t := by
    induction q using Quotient.inductionOn with
    | h a =>
      simp only [F, smoothLevelContinuousOrbit_apply]
      let b : D.AdelicPoints := (a.1.val * g t, a.2)
      have hd := hasDerivAt_smoothLevelPointsExp D C χ J φ b X
      rw [← sub_self t] at hd
      have hd' := (hd.comp_sub_const t t).const_mul ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val
      refine hd'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      have hmul : g t * g (s - t) = g s := by
        change D.pointsExp C (t • X) * D.pointsExp C ((s - t) • X) = D.pointsExp C (s • X)
        rw [← pointsExp_smul_add D C X, add_sub_cancel]
      change ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val * φ.1.1.1 (a.1.val * g s, a.2) =
        ((finiteScaleCharacter σ χ a.2)⁻¹ : ℂˣ).val * φ.1.1.1 ((a.1.val * g t) * g (s - t), a.2)
      rw [mul_assoc, hmul]
  have hd := hasDerivAt_continuousOrbit (F φ) (F (lie(X) φ)) (hF _).continuousAt hderiv
  have hL2 := ((T).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h0 : g 0 = 1 := by
    change D.pointsExp C (0 • X) = 1
    rw [zero_smul, D.pointsExp_zero]
  have hvalue : T (F (lie(X) φ) 0) = j (lie(X) φ) := by
    change T (smoothLevelContinuousOrbit D C χ J hJ (g 0) (lie(X) φ)) = _
    rw [h0, smoothLevelContinuousOrbit_one]
    rfl
  have hfun : (fun t => T (F φ t)) = fun t => ρ (g t) (j φ) := funext fun t =>
    smoothLevelContinuousOrbit_toLp D C χ J hJ ν hν (g t) φ
  change HasDerivAt (fun t => T (F φ t)) (T (F (lie(X) φ) 0)) 0 at hL2
  rwa [hfun, hvalue] at hL2

/-- The compact action on smooth level functions agrees with the normalized quotient action. -/
theorem smoothLevelL2_compact (k : K∞) (φ : Level) :
    j (Kact k φ) = ρ k.val (j φ) := by
  rw [← smoothLevelContinuousOrbit_toLp D C χ J hJ ν hν k.val φ]
  change T (smoothLevelContinuousQuotient D C χ J hJ (Kact k φ)) =
    T (smoothLevelContinuousOrbit D C χ J hJ k.val φ)
  apply congrArg T
  apply ContinuousMap.ext
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
    rw [smoothLevelContinuousOrbit_apply]
    change smoothCharacterQuotient D C χ (Kact k φ).val (Quotient.mk _ a) = _
    rw [smoothCharacterQuotient_mk]
    change _ * (D.realTranslation k.val (D.rationalToSmooth φ.1.1)).val (a.1.val, a.2) = _
    rw [D.realTranslation_apply_coe]
    rfl

/-- The compact intertwiner from smooth level functions into the quotient Hilbert space. -/
def smoothLevelL2CompactIntertwiner :
    (Kact).IntertwiningMap (D.kottwitzQuotientCompactRepresentation C χ ν hν) where
  toLinearMap := j
  isIntertwining' := fun k => LinearMap.ext (smoothLevelL2_compact D C χ J hJ ν hν k)

/-- The Hilbert realization preserves invariance under the compact open finite level. -/
theorem smoothLevelL2_fixed (φ : Level) {k : Gf} (hk : k ∈ J) :
    π ((1, k) : H) (j φ) = j φ := by
  let a : H := (1, k)
  let g := smoothCharacterQuotient D C χ φ.val
  have hg (q : Q) : g (τ a q) = g q := by
    induction q using Quotient.inductionOn with
    | h b =>
      change smoothCharacterQuotient D C χ φ.val (τ a (Quotient.mk _ b)) =
        smoothCharacterQuotient D C χ φ.val (Quotient.mk _ b)
      rw [rightTranslate_mk Λ a b, smoothCharacterQuotient_mk, smoothCharacterQuotient_mk]
      have hχk := finiteScaleCharacter_eq_one_of_mem_compact σ χ J.toSubgroup hJ hk
      have hf := smoothLevel_fixed D C χ J φ ⟨k, hk⟩ (b.1.val, b.2)
      change ((finiteScaleCharacter σ χ (b.2 * k))⁻¹ : ℂˣ).val *
        φ.1.1.1 ((b.1 * 1).val, b.2 * k) = _
      rw [map_mul, hχk, mul_one, mul_one, hf]
  apply Lp.ext
  have hcoe := smoothLevelL2_coeFn D C χ J hJ ν φ
  filter_upwards [quotientRightRegular_coeFn Λ ν hν a (j φ),
    (hν a).quasiMeasurePreserving.ae_eq_comp hcoe, hcoe] with q h1 h2 h3
  exact h1.trans (h2.trans ((hg q).trans h3.symm))

end Langlands.Shimura.KottwitzGlobal
