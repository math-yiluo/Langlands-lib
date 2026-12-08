import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicL2
import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! # The real differential on the Harris automorphic quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000

open NumberField MeasureTheory Filter
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)

variable (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

local notation "Forms" => D.automorphicCharacterForms C
  (D.positiveRealScalarStabilizer C) (D.kottwitzPositiveScalarCharacter χ)

open scoped TensorProduct
open Set

private theorem hasDerivAt_continuousMap {Q₀ : Type*} [TopologicalSpace Q₀] [CompactSpace Q₀]
    (f d : ℝ → C(Q₀, ℂ))
    (hd : ContinuousAt d 0) (h : ∀ t q, HasDerivAt (fun s => f s q) (d t q) t) :
    HasDerivAt f (d 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hnear := hd.eventually (Metric.ball_mem_nhds (d 0) hε)
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [zero_add]
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg t))).mpr fun q => ?_
  let u : ℝ → ℂ := (fun s => f s q) - (fun s : ℝ => s • d 0 q)
  have hu (s : ℝ) : HasDerivAt u (d s q - d 0 q) s := by
    simpa only [u, one_smul] using (h s q).sub ((hasDerivAt_id' s).smul_const (d 0 q))
  have hb (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖d s q - d 0 q‖ ≤ ε := by
    have hs0 : |s| ≤ |t| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hs
    have hsδ : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact hs0.trans_lt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)
    have he : ‖d s - d 0‖ < ε := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hδbound hsδ
    exact ((d s - d 0).norm_coe_le_norm q).trans he.le
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u) (f' := fun s => d s q - d 0 q) (s := uIcc 0 t) (x := 0) (y := t)
    (fun s _ => (hu s).hasDerivWithinAt) hb (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simpa only [u, Pi.sub_apply, zero_add, sub_zero, zero_smul, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, sub_right_comm] using hm

local notation "Gℝ" => D.rationalInvolution.Points ℝ
local notation "G₁" => normOne σ
local notation "c(" g ")" => ((χ (scalarCentral σ (scale σ g)))⁻¹ : ℂˣ).val
local notation "z(" g ")" => ((normalized σ g, 1) : H)

/-- The real orbit of a descended automorphic form as a continuous quotient
function. The positive scalar of the translating element contributes the
inverse central character. -/
def kottwitzAutomorphicContinuousOrbit (g : Gℝ) (φ : Forms) : C(Q, ℂ) :=
  c(g) • (D.kottwitzAutomorphicContinuousQuotient C χ φ).comp
    ⟨rightTranslate Λ z(g), Langlands.Global.LeftCosetSpace.continuous_rightTranslate Λ z(g)⟩

@[simp]
theorem kottwitzAutomorphicContinuousOrbit_one (φ : Forms) :
    D.kottwitzAutomorphicContinuousOrbit C χ 1 φ = D.kottwitzAutomorphicContinuousQuotient C χ φ := by
  ext q
  have hscale : scale σ 1 = 1 := scale_normOne σ (1 : G₁)
  have hnorm : normalized σ 1 = 1 := (normalizedHom σ).map_one
  have hsc : scalarCentral σ 1 = 1 := Subtype.ext (map_one (scalarPoint σ))
  have hz : z((1 : Gℝ)) = (1 : H) := Prod.ext hnorm rfl
  change c((1 : Gℝ)) * (D.kottwitzAutomorphicContinuousQuotient C χ φ)
    (rightTranslate Λ z((1 : Gℝ)) q) = _
  rw [hscale, hsc, map_one, inv_one, Units.val_one, one_mul, hz, rightTranslate_one]

theorem kottwitzAutomorphicContinuousOrbit_apply_mk (g : Gℝ) (φ : Forms) (x : H) :
    D.kottwitzAutomorphicContinuousOrbit C χ g φ (Quotient.mk _ x) =
      ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val * φ.val.val (x.1.val * g, x.2) := by
  let xg : H := (x.1 * normalized σ g, x.2)
  let y : H := z(g)
  have hp : x * y = xg := Prod.ext rfl (mul_one _)
  have hn0 := normalized_scalarPoint_mul_normOne σ 1 x.1
  change normalized σ (scalarPoint σ 1 * x.1.val) = x.1 at hn0
  rw [map_one, one_mul] at hn0
  have hn : normalized σ (x.1.val * g) = xg.1 :=
    (map_mul (normalizedHom σ) _ _).trans (congrArg (· * normalized σ g) hn0)
  have hs : scale σ (x.1.val * g) = scale σ g := by rw [scale_mul, scale_normOne, one_mul]
  have hf := D.automorphicCharacterNormOneRestriction_reconstruct C
    (D.kottwitzPositiveScalarCharacter χ) φ (x.1.val * g) x.2
  rw [D.kottwitzPositiveScalarCharacter_apply χ] at hf
  change φ.val.val (x.1.val * g, x.2) = c(x.1.val * g) *
    φ.val.val ((normalized σ (x.1.val * g)).val, x.2) at hf
  rw [hs, hn] at hf
  change c(g) * D.kottwitzAutomorphicQuotient C χ φ (rightTranslate Λ y (Quotient.mk _ x)) = _
  rw [rightTranslate_mk Λ y x, hp, D.kottwitzAutomorphicQuotient_mk C χ φ xg, hf]
  exact mul_left_comm _ _ _

private theorem continuous_kottwitzAutomorphicContinuousOrbit (hχ : Continuous χ)
    (φ : Forms) : Continuous (fun g : Gℝ => D.kottwitzAutomorphicContinuousOrbit C χ g φ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hscalar : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  have hc : Continuous (fun g : Gℝ => c(g)) :=
    Units.continuous_val.comp (continuous_inv.comp (hχ.comp (hscalar.comp (continuous_scale σ))))
  let Z : Gℝ → H := fun g => z(g)
  have hZ : Continuous Z :=
    (continuous_normalized σ).prodMk (continuous_const : Continuous (fun _ : Gℝ => (1 : Gf)))
  let u : Gℝ × Q → H × Q := fun p => (Z p.1, p.2)
  have hu : Continuous u := (hZ.comp continuous_fst).prodMk continuous_snd
  have htranslate := (continuous_rightTranslate_uncurry Λ).comp hu
  change Continuous (fun p : Gℝ × Q => c(p.1) *
    (D.kottwitzAutomorphicContinuousQuotient C χ φ) (rightTranslate Λ (Z p.1) p.2))
  exact (hc.comp continuous_fst).mul
    ((D.kottwitzAutomorphicContinuousQuotient C χ φ).continuous.comp htranslate)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution))) [IsFiniteMeasure ν]
  (hν : ∀ g : QuotientPoints D.rationalInvolution,
    MeasurePreserving (rightTranslate (rationalSubgroup D.rationalInvolution) g) ν ν)

local notation "π" => quotientRightRegular Λ ν hν
local notation "L2" => Lp ℂ 2 ν
local notation "T" => (ContinuousMap.toLp 2 ν ℂ : C(Q, ℂ) →L[ℂ] L2)

private theorem kottwitzAutomorphicContinuousOrbit_toLp (g : Gℝ) (φ : Forms) :
    T (D.kottwitzAutomorphicContinuousOrbit C χ g φ) =
      extendNormOneAction σ χ⁻¹ ((π).comp (MonoidHom.inl G₁ Gf)) g
        (D.kottwitzAutomorphicL2 C χ ν φ) := by
  let v := D.kottwitzAutomorphicL2 C χ ν φ
  let v' := π z(g) v
  change T (D.kottwitzAutomorphicContinuousOrbit C χ g φ) = c(g) • v'
  have hv := (hν z(g)).quasiMeasurePreserving.ae_eq_comp (D.kottwitzAutomorphicL2_coeFn C χ ν φ)
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) ν
    (D.kottwitzAutomorphicContinuousOrbit C χ g φ),
    hv, quotientRightRegular_coeFn Λ ν hν z(g) v, Lp.coeFn_smul c(g) v'] with q hf hq hw hc
  rw [hf, hc]
  exact congrArg (c(g) * ·) (hw.trans hq).symm

local notation "lie(" X ")" => D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C)
  (D.kottwitzPositiveScalarCharacter χ) (D.positiveRealScalarStabilizer_ad C) ((1 : ℂ) ⊗ₜ[ℝ] X)

/-- In the quotient Hilbert space, differentiating the real exponential
orbit of an automorphic form gives the class of its Lie derivative. -/
theorem hasDerivAt_kottwitzAutomorphicL2 (hχ : Continuous χ) (X : D.realLieAlgebra) (φ : Forms) :
    HasDerivAt (fun t : ℝ => extendNormOneAction σ χ⁻¹ ((π).comp (MonoidHom.inl G₁ Gf))
      (D.pointsExp C (t • X)) (D.kottwitzAutomorphicL2 C χ ν φ))
      (D.kottwitzAutomorphicL2 C χ ν (lie(X) φ)) 0 := by
  let g (t : ℝ) := D.pointsExp C (t • X)
  let F (f : Forms) (t : ℝ) := D.kottwitzAutomorphicContinuousOrbit C χ (g t) f
  have hg : Continuous g := continuous_pointsExp_smul D C X
  have hF (f : Forms) : Continuous (F f) :=
    (D.continuous_kottwitzAutomorphicContinuousOrbit C χ hχ f).comp hg
  have hderiv (t : ℝ) (q : Q) : HasDerivAt (fun s => F φ s q) (F (lie(X) φ) t q) t := by
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [F, kottwitzAutomorphicContinuousOrbit_apply_mk]
      let a : D.AdelicPoints := (x.1.val * g t, x.2)
      have hd := D.hasDerivAt_automorphicPointsExp C φ.val a X
      rw [← sub_self t] at hd
      have hd' := (hd.comp_sub_const t t).const_mul ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val
      change HasDerivAt (fun s => ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val *
        φ.val.val ((x.1.val * g t) * g (s - t), x.2)) _ t at hd'
      refine hd'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      have hmul : g t * g (s - t) = g s := by
        change D.pointsExp C (t • X) * D.pointsExp C ((s - t) • X) = D.pointsExp C (s • X)
        rw [← pointsExp_smul_add D C X, add_sub_cancel]
      change ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val * φ.val.val (x.1.val * g s, x.2) =
        ((finiteScaleCharacter σ χ x.2)⁻¹ : ℂˣ).val * φ.val.val ((x.1.val * g t) * g (s - t), x.2)
      rw [mul_assoc, hmul]
  have hd := hasDerivAt_continuousMap (F φ) (F (lie(X) φ)) (hF _).continuousAt hderiv
  have hL2 := ((T).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h0 : g 0 = 1 := by
    change D.pointsExp C (0 • X) = 1
    rw [zero_smul, pointsExp_zero]
  have hvalue : T (F (lie(X) φ) 0) = D.kottwitzAutomorphicL2 C χ ν (lie(X) φ) := by
    change T (D.kottwitzAutomorphicContinuousOrbit C χ (g 0) (lie(X) φ)) = _
    rw [h0, kottwitzAutomorphicContinuousOrbit_one]
    rfl
  have hfunc : (fun t : ℝ => T (F φ t)) = _ := funext fun t =>
    D.kottwitzAutomorphicContinuousOrbit_toLp C χ ν hν (g t) φ
  change HasDerivAt (fun t => T (F φ t)) (T (F (lie(X) φ) 0)) 0 at hL2
  rw [hfunc, hvalue] at hL2
  exact hL2

end Langlands.Shimura.CentralSimpleUnitaryData
