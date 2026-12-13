import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Langlands.HarmonicAnalysis.Distribution.RankOneWallCutoff
import Langlands.Representation.Archimedean.RankOneNullQuadraticEquation

/-! # The transverse equation after testing in the central directions -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ContDiff Distributions Topology
open Langlands.Analysis Langlands.HarmonicAnalysis

namespace Langlands.Archimedean

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {U : Opens Z} {V : Opens ℝ}

local notation "W" => productTestDomain U V
local notation "Tests" => 𝓓(W, ℝ)
local notation "R" => rankOneRadialTransposeTest

variable (C : LinearMap.BilinForm ℝ Z) (hC : C.Nondegenerate)
local notation "B" => rankOneCentralLaplacianTest C hC
local notation "L" => bilinFormLaplacianTestCLM C hC (Module.finBasis ℝ Z)

theorem isRankOneTangentialTestOperator_central :
    IsRankOneTangentialTestOperator (B : Tests →L[ℝ] Tests) := by
  refine ⟨?_, rankOneCentralLaplacianTest_power C hC⟩
  intro f
  refine closure_minimal ?_ (isClosed_tsupport _)
  rintro ⟨z, q⟩ hx
  by_contra hn
  have hz : z ∉ tsupport (fun y => f (y, q)) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    exact (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      (continuous_id.prodMk (continuous_const (y := q)) |>.tendsto z)
  have he : iteratedFDeriv ℝ 2 (fun y => f (y, q)) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_iteratedFDeriv_subset 2 h))
  exact hx (by simp [rankOneCentralLaplacianTest_apply, bilinFormLaplacian, he])

private theorem lap_mul_const (f : Z → ℝ) (hf : ContDiff ℝ 2 f) (s : ℝ) (z : Z) :
    bilinFormLaplacian C hC (Module.finBasis ℝ Z) (fun x => f x * s) z =
      bilinFormLaplacian C hC (Module.finBasis ℝ Z) f z * s := by
  let A := (ContinuousLinearMap.mul ℝ ℝ).flip s
  change bilinFormLaplacian C hC _ (A ∘ f) z = A _
  simp only [bilinFormLaplacian, A.iteratedFDeriv_comp_left hf.contDiffAt le_rfl, map_sum]
  rfl

theorem rankOneCentralLaplacianTest_multiplier {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (t : ℝ) (f : Tests) : B (rankOneNormalMultiplier hχ t f) = rankOneNormalMultiplier hχ t (B f) := by
  ext ⟨z, q⟩
  simp only [rankOneCentralLaplacianTest_apply, rankOneNormalMultiplier_apply]
  exact lap_mul_const C hC (fun x => f (x,q))
    ((f.contDiff.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)) _ _

/-- The product of a central test and a transverse test. -/
def rankOneWallTest (a : 𝓓(U, ℝ)) (φ : 𝓓(V, ℝ)) : Tests := by
  let f (x : Z × ℝ) := a x.1 * φ x.2
  have hs : tsupport f ⊆ tsupport a ×ˢ tsupport φ := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro x hx
    exact ⟨subset_tsupport a fun h => hx (by simp [f, h]),
      subset_tsupport φ fun h => hx (by simp [f, h])⟩
  exact ⟨f, (a.contDiff.comp contDiff_fst).mul (φ.contDiff.comp contDiff_snd),
    (a.hasCompactSupport.prod φ.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Set.prod_mono a.tsupport_subset φ.tsupport_subset)⟩

omit [FiniteDimensional ℝ Z] in
@[simp] theorem rankOneWallTest_apply (a : 𝓓(U, ℝ)) (φ : 𝓓(V, ℝ)) (x : Z × ℝ) :
    rankOneWallTest a φ x = a x.1 * φ x.2 := rfl

theorem rankOneCentralLaplacianTest_wallTest (a : 𝓓(U, ℝ)) (φ : 𝓓(V, ℝ)) :
    B (rankOneWallTest a φ) = rankOneWallTest (L a) φ := by
  ext ⟨z, q⟩
  simp only [rankOneCentralLaplacianTest_apply, rankOneWallTest_apply, bilinFormLaplacianTestCLM_apply]
  exact lap_mul_const C hC a (a.contDiff.of_le (by simp)) _ _

theorem rankOneRadialTransposeTest_wallTest (a : 𝓓(U, ℝ)) (φ : 𝓓(V, ℝ)) (z : Z) (q : ℝ) :
    (R (rankOneWallTest a φ) (z,q) : ℂ) =
      (a z : ℂ) * rankOneRadialTranspose (fun t => (φ t : ℂ)) q := by
  let ψ := fun t => (φ t : ℂ)
  have hψ : ContDiff ℝ 2 ψ := Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))
  have hd : deriv (fun s => (a z : ℂ) * ψ s) = fun s => (a z : ℂ) * deriv ψ s := by
    funext s
    exact ((hψ.differentiable (by norm_num) s).hasDerivAt.const_mul _).deriv
  have hd' := ((hψ.differentiable_deriv_two q).hasDerivAt.const_mul (a z : ℂ)).deriv
  simp only [ofReal_rankOneRadialTransposeTest_apply, rankOneWallTest_apply, Complex.ofReal_mul,
    rankOneRadialTranspose]
  erw [hd, hd']
  dsimp only [ψ]
  ring

variable [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [SFinite μ] (θ : Z × ℝ → ℂ)

/-- The density averaged against a central test, as a function of `q`. -/
def rankOneWallAverage (a : 𝓓(U, ℝ)) (q : ℝ) : ℂ :=
  ∫ z, (a z : ℂ) * θ (z,q) ∂μ

local notation "A" => rankOneWallAverage μ θ
local notation "T" => Distribution.ofFun W θ (μ.prod volume) ⊤

/-- Right side of the radial equation after integration in the central directions. -/
def rankOneWallSource (k : ℝ) (ev : ℂ) (a : 𝓓(U, ℝ)) (q : ℝ) : ℂ :=
  (k : ℂ)⁻¹ * (ev * A a q - A (L a) q)

omit [FiniteDimensional ℝ Z] in
private theorem eval_separated (hθ : LocallyIntegrableOn θ W (μ.prod volume))
    (a : 𝓓(U, ℝ)) (ψ : ℝ → ℂ) (f : Tests)
    (hf : ∀ z q, (f (z,q) : ℂ) = (a z : ℂ) * ψ q) :
    Integrable (fun q => A a q * ψ q) ∧ T f = ∫ q, A a q * ψ q := by
  have hi := f.integrable_smul hθ
  have he : (fun q : ℝ => ∫ z, f (z,q) • θ (z,q) ∂μ) = fun q => A a q * ψ q := by
    funext q
    rw [rankOneWallAverage, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    rw [Complex.real_smul, hf]
    ring
  rw [← he, Distribution.ofFun_apply hθ]
  exact ⟨hi.integral_prod_right, integral_prod_symm _ hi⟩

/-- For Lebesgue measure in the transverse coordinate, agreement off the wall
suffices to obtain the weak equation on the full transverse interval. -/
theorem rankOneWallAverage_equation {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S : 𝓓'(W, ℂ))
    (hθ : LocallyIntegrableOn θ W (μ.prod volume))
    (hs : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} → S f = T f)
    (hS : ∀ f : Tests, S (k • R f + B f) = ev * S f)
    (a : 𝓓(U, ℝ)) (φ : 𝓓(V, ℝ)) :
    let ψ := fun q => (φ q : ℂ)
    let H := fun q => A a q * rankOneRadialTranspose ψ q -
      rankOneWallSource C hC μ θ k ev a q * ψ q
    Integrable H ∧ (∫ q, H q) = 0 := by
  intro ψ H
  have hμ : ∀ᵐ x ∂μ.prod (volume : Measure ℝ), x.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0 : ℝ))
  have he := eq_ofFun_of_rankOneWallEigen (isRankOneTangentialTestOperator_central C hC)
    (rankOneCentralLaplacianTest_multiplier C hC) hk ev S hμ hθ hs hS
  have hf (b : 𝓓(U, ℝ)) := eval_separated μ θ hθ b ψ (rankOneWallTest b φ)
    (fun z q => Complex.ofReal_mul _ _)
  obtain ⟨hi, hI⟩ := hf a
  obtain ⟨hj, hJ⟩ := hf (L a)
  obtain ⟨hr, hR⟩ := eval_separated μ θ hθ a (rankOneRadialTranspose ψ)
    (R (rankOneWallTest a φ)) (rankOneRadialTransposeTest_wallTest a φ)
  have hx := hS (rankOneWallTest a φ)
  rw [he, map_add, map_smul, Complex.real_smul, rankOneCentralLaplacianTest_wallTest,
    hR, hJ, hI] at hx
  have hg : H = fun q => A a q * rankOneRadialTranspose ψ q -
      (k : ℂ)⁻¹ * (ev * (A a q * ψ q) - A (L a) q * ψ q) := by
    funext q
    dsimp only [H, rankOneWallSource]
    ring
  rw [hg]
  have hsub : Integrable (fun q => ev * (A a q * ψ q) - A (L a) q * ψ q) := (hi.const_mul ev).sub hj
  refine ⟨hr.sub (hsub.const_mul _), ?_⟩
  erw [integral_sub hr (hsub.const_mul _), integral_const_mul,
    integral_sub (hi.const_mul ev) hj, integral_const_mul, ← hx, add_sub_cancel_right,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hk), sub_self]

/-- The first derivatives of the two regularized central averages agree when
the averages have smooth half-line formulas solving the ordinary equations. -/
theorem deriv_eq_of_rankOneWallAverage {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S : 𝓓'(W, ℂ))
    (hθ : LocallyIntegrableOn θ W (μ.prod volume))
    (hs : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} → S f = T f)
    (hS : ∀ f : Tests, S (k • R f + B f) = ev * S f)
    (a : 𝓓(U, ℝ)) (hV : (0 : ℝ) ∈ V) {r : ℝ} (hr : 0 < r)
    (Fpos Fneg : ℝ → ℂ) (hp : ContDiff ℝ 2 Fpos) (hn : ContDiff ℝ 2 Fneg)
    (hpos : ∀ t ∈ Ioo 0 r, (t : ℂ) * A a (t ^ 2) = Fpos t)
    (hneg : ∀ t ∈ Ioo 0 r, (t : ℂ) * A a (-(t ^ 2)) = Fneg t)
    (hODEpos : ∀ t ∈ Ioo 0 r, deriv (deriv Fpos) t =
      (t : ℂ) * rankOneWallSource C hC μ θ k ev a (t ^ 2))
    (hODEneg : ∀ t ∈ Ioo 0 r, deriv (deriv Fneg) t =
      -((t : ℂ) * rankOneWallSource C hC μ θ k ev a (-(t ^ 2)))) :
    deriv Fpos 0 = deriv Fneg 0 := by
  have hI : Ioo (-(r ^ 2)) (r ^ 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by simpa using sq_pos_of_pos hr) (sq_pos_of_pos hr)
  obtain ⟨b, hb, hK, hd, -, hb0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem (V.isOpen.mem_nhds hV) hI)
  let φ : 𝓓(V, ℝ) := ⟨b, hd, hK, hb.trans inter_subset_left⟩
  let ψ := fun q => (φ q : ℂ)
  have hψ : ContDiff ℝ 2 ψ := Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))
  have ht : tsupport ψ ⊆ Ioo (-(r ^ 2)) (r ^ 2) := by
    refine Subset.trans ?_ (hb.trans inter_subset_right)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact subset_tsupport b (fun h => hx (by change (b x : ℂ) = 0; simp [h]))
  have hz (x : ℝ) (hx : x ∉ Ioo (-(r ^ 2)) (r ^ 2)) :
      ψ x = 0 ∧ deriv ψ x = 0 ∧ deriv (deriv ψ) x = 0 := by
    have ho : x ∉ tsupport ψ := mt (@ht x) hx
    exact ⟨image_eq_zero_of_notMem_tsupport ho,
      image_eq_zero_of_notMem_tsupport (fun h => ho (tsupport_deriv_subset h)),
      image_eq_zero_of_notMem_tsupport (fun h => ho (tsupport_deriv_subset (tsupport_deriv_subset h)))⟩
  have h₁ := hz (r ^ 2) (by simp)
  have h₂ := hz (-(r ^ 2)) (by simp)
  obtain ⟨hi, hw⟩ := rankOneWallAverage_equation C hC μ θ hk ev S hθ hs hS a φ
  refine deriv_eq_of_rankOneRadialTranspose hr (A a) (rankOneWallSource C hC μ θ k ev a)
    ψ Fpos Fneg hψ hp hn hpos hneg hODEpos hODEneg ?_ h₁.1 h₂.1 h₁.2.1 h₂.2.1
    hi.intervalIntegrable ?_
  · change (b 0 : ℂ) ≠ 0
    simp [hb0]
  refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).trans hw
  intro x hx
  by_contra he
  obtain ⟨h, h', h''⟩ := hz x (fun h => he (Ioo_subset_Ioc_self h))
  exact hx (by simp [rankOneRadialTranspose, h, h', h''])

end Langlands.Archimedean
