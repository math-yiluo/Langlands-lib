import Langlands.Analysis.Meromorphic.CompactJetIntegralPointNormalization
import Langlands.Covering.KazhdanPatterson.KPBanachRealAngleNormalization
import Langlands.Covering.KazhdanPatterson.KPRealPlaceSimpleNormalization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RankOneJetIntegralContinuations

/-! # Real-place normalization with a varying right argument -/

noncomputable section

open NumberField Set MeasureTheory TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Archimedean.RealBlockRotation Langlands.Covering.GenuineAutomorphic
open Langlands.Archimedean.RealSwapLandingRankOne (cotan)
open Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Classical Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

private theorem exists_realCotangentNormalization (n : ℕ) (parity : Fin 2) (f : ℝ → ℂ)
    (hf : ContDiff ℝ 1 f) (hends : parity ≠ 0 → f 0 + f Real.pi = 0) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {s | -1 < s.re} ∧ ∀ s : ℂ, 0 < s.re →
      R s = gammaReal.denominator ((n : ℂ) * s + (parity.val : ℂ)) *
        ∫ t : ℝ, cotangentMellinWeight s t * f (cotangentAngle t) := by
  have hℝ : (NormedSpace.complexToReal : NormedSpace ℝ ℂ) =
      (inferInstance : NormedSpace ℝ ℂ) := by
    apply NormedSpace.ext
    funext r x
    exact IsScalarTower.algebraMap_smul ℂ r x
  obtain ⟨hRD, hRC⟩ := kpBanachRealAngleNormalization_spec (E := ℂ) n parity f
    (by rw [hℝ]; exact hf) hends
  refine ⟨kpBanachRealAngleNormalization n parity f, hRD, fun s hs => ?_⟩
  have hcot : HasCotangentAmplitude (fun t => cotangentMellinWeight s t * f (cotangentAngle t))
      f s := by
    intro θ hθ
    simp [cotangentMellinWeight, cotangentAngle_cotan hθ, smul_eq_mul]
  have hval := hRC s hs
  have hchange := hcot.integral_eq_angleIntegral
  rw [hℝ] at hval hchange
  exact hval.trans (congrArg (gammaReal.denominator ((n : ℂ) * s + (parity.val : ℂ)) * ·) hchange.symm)

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {i j : Fin (m + 1)} {v : NumberField.InfinitePlace K} (hv : v.IsReal) (χ : HeckeCharacter K)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "V" => (Fin (m + 1) → ℂ)
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)
local notation "Jet" => compactTestJetSpace (F := ℂ)

/-- In the lifted real cotangent chart, a holomorphic operator on nested jets
evaluates the reciprocal-gamma-normalized simple integral as a jet in the right
variable. The input jet records the section on the compact rotation interval. -/
def KPRealPlaceRightJetNormalizationStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → IsCoveringMap p → ∀ (hA : ∀ a : A, a ^ n = 1),
  ∀ (hij : j.val = i.val + 1), IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (Kθ : Compacts ℝ) (Kx : Compacts X) (qθ qx : ℕ), 1 < qθ →
  let u (ν : V) := (dᵥ).exponent / (n : ℂ) + (ν i - ν j)
  let γ (s : ℂ) := gammaReal.denominator ((n : ℂ) * s + ((dᵥ).parity.val : ℂ))
  ∃ (k : ℝ → E) (B : ℂ → compactTestJetSpace (F := Jet Kx qx) Kθ qθ →L[ℂ] Jet Kx qx),
    Continuous k ∧ (∀ θ, p (k θ) = (Pᵥ).inclusion (m + 1) (blockRotation (m + 1) i θ)) ∧
    DifferentiableOn ℂ B {s | -1 < s.re} ∧
    ∀ (ν : V) (F : E → ℂ),
      IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) F →
      ∀ (g : X → E) (η : X → ℂ) (J : compactTestJetSpace (F := Jet Kx qx) Kθ qθ),
        (∀ θ ∈ Icc 0 Real.pi, ∀ x,
          nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (θ, x) J = η x * F (k θ * g x)) →
        0 < (u ν).re → ∀ x,
          compactTestJetEval Kx qx x (B (u ν) J) =
            γ (u ν) * (η x * ∫ t : ℝ,
              F (k (Real.pi / 2) * kpRealPlaceSimpleRootLift D hv hA hij.symm t * g x))

theorem kpRealPlaceRightJetNormalization :
    KPRealPlaceRightJetNormalizationStatement (X := X) D c hv χ U ω (i := i) (j := j) := by
  intro hζ hp hA hij hχ Kθ Kx qθ qx hq u γ
  let H : Set ℂ := {s | -1 < s.re}
  let C : Set ℂ := {s | 0 < s.re}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hHC : IsPreconnected H :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (-1 : ℝ)).isPreconnected
  have hC : IsOpen C := isOpen_lt continuous_const Complex.continuous_re
  have hγ : Differentiable ℂ γ :=
    gammaReal.entire.comp ((differentiable_id.const_mul (n : ℂ)).add_const ((dᵥ).parity.val : ℂ))
  have hd : TruncatedMellin.denominator (0 + 1) =
      fun s => 1 * ∏ a ∈ ({0} : Finset ℂ), (s - a) := by
    funext s
    simp [TruncatedMellin.denominator]
  have hT : HasCompactJetIntegralContinuation (Jet Kx qx) Kθ qθ volume cotangentAngle
      cotangentMellinWeight (fun s => 1 * ∏ a ∈ ({0} : Finset ℂ), (s - a)) H C := by
    simpa only [hd, Nat.zero_add, Nat.cast_one, Function.id_comp] using
      hasCompactJetIntegralContinuation_cotangent (F := Jet Kx qx) Kθ qθ 0
        hq (B := id) contDiff_id
  obtain ⟨B, hB, hInt, hVal⟩ := hT.normalize_of_point_evaluations {0} one_ne_zero hH hHC
    (by norm_num [H] : (1 : ℂ) ∈ H) (hC.mem_nhds (by norm_num [C] : (1 : ℂ) ∈ C))
    (by intro a ha; simp_all [H])
    (fun s hs => lt_trans (by norm_num : (-1 : ℝ) < 0) hs)
    (by intro s hs; simp only [Finset.mem_singleton]; exact fun he => by simp [C, he] at hs)
    hγ.differentiableOn
  obtain ⟨k, x, a, hk, hk₀, _, hkproj, _, _, hxproj, hx, _, ha₀, haadd, haproj, hchart⟩ :=
    kpAdelicRealAngleChart Pᵥ U hp hij
  obtain ⟨hpos, hodd⟩ := kpRealAngleCovariance hv χ D c U hζ hA hij hχ
  let L := (borelUnipotentSplitting (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D hA) (Nat.pos_of_neZero n)
    (kpNumberFieldAdelicProjection_surjective D)).val
  have hL : IsCompatibleBorelLift U L :=
    isCompatibleBorelLift_splitting U (Nat.pos_of_neZero n) _ _
      (kpNumberFieldAdelicProjection_surjective D)
  have hroot (t : ℝ) : x t = kpRealPlaceSimpleRootLift D hv hA hij.symm t := by
    obtain ⟨b, e, h, z, hz⟩ := hx t
    change x t = L ((Pᵥ).upperUnipotentInclusion (kpRealSimpleRoot hij.symm t))
    rw [hz, ← hL h z]
    congr 1
    apply Subtype.ext
    change blockUnipotent h (Multiplicative.toAdd z) = (Pᵥ).inclusion (m + 1) (kpRealSimpleRoot hij.symm t).val
    rw [← U.isUnipotentLift h]
    change p (U.lift h z) = _
    rw [← hz, hxproj]
    exact congrArg ((Pᵥ).inclusion (m + 1)) (Units.ext rfl)
  refine ⟨k, B, hk, hkproj, hB, fun ν F hF g η J hJ hν y => ?_⟩
  have htests (y : X) :
      ∃ R : ℂ → ℂ, DifferentiableOn ℂ R H ∧ ∀ s ∈ C,
        R s = γ s * ∫ t : ℝ, cotangentMellinWeight s t *
          nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (cotangentAngle t, y) J := by
    let Fθ (θ : ℝ) := nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (θ, y) J
    have hFθ : ContDiff ℝ 1 Fθ := by
      obtain ⟨f, hf⟩ := J.property
      have hJf : compactTestJet Kθ qθ f = J := Subtype.ext hf
      have hf₁ : ContDiff ℝ 1 f := f.contDiff.of_le (by exact_mod_cast hq.le)
      let e : Jet Kx qx →L[ℝ] ℂ := (compactTestJetEval Kx qx y).restrictScalars ℝ
      simpa only [Fθ, nestedCompactTestJetEval, ContinuousLinearMap.comp_apply, ← hJf,
        compactTestJetEval_apply, e, Function.comp_def, ContinuousLinearMap.coe_restrictScalars']
        using e.contDiff.comp hf₁
    have hEnds (ho : (dᵥ).parity ≠ 0) : Fθ 0 + Fθ Real.pi = 0 := by
      have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      have hπ : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
      change nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (0, y) J +
        nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (Real.pi, y) J = 0
      rw [hJ 0 h0 y, hJ Real.pi hπ y, hk₀, one_mul, ← mul_add,
        hodd k (hkproj Real.pi) ν F hF ho (g y), mul_zero]
    exact exists_realCotangentNormalization n (dᵥ).parity Fθ hFθ hEnds
  have hU (s : ℝ) (z₀ : E) : F (x s * z₀) = F z₀ := by
    obtain ⟨b, e, h, z, hz⟩ := hx s
    rw [hz, hF.2 h z]
  have hpoint (t : ℝ) :
      F (k (Real.pi / 2) * kpRealPlaceSimpleRootLift D hv hA hij.symm t * g y) =
        cotangentMellinWeight (u ν) t * F (k (cotangentAngle t) * g y) := by
    let θ := cotangentAngle t
    have hθ : θ ∈ Ioo 0 Real.pi := cotangentAngle_mem_Ioo t
    have hfactor := hchart θ hθ
    rw [show cotan θ = t from cotan_cotangentAngle t, hroot] at hfactor
    rw [hfactor, mul_assoc, hU, mul_assoc, hpos a ha₀ haadd haproj ν F hF]
    apply congrArg (· * F (k θ * g y))
    have hsin := Real.sin_pos_of_mem_Ioo hθ
    change Complex.exp ((u ν + 1) * (Real.log (Real.sin θ) : ℂ)) =
      (Real.sin θ : ℂ) ^ (u ν + 1)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hsin.ne'),
      ← Complex.ofReal_log hsin.le, mul_comm]
  rw [hVal J htests (u ν) hν, compactTestJetEval_smul_integral Kx qx y (hInt (u ν) hν J)]
  apply congrArg (γ (u ν) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  let θ := cotangentAngle t
  have hθ : θ ∈ Ioo 0 Real.pi := cotangentAngle_mem_Ioo t
  change compactTestJetEval Kx qx y
    (cotangentMellinWeight (u ν) t • compactTestJetEval (F := Jet Kx qx) Kθ qθ θ J) =
    η y * F (k (Real.pi / 2) * kpRealPlaceSimpleRootLift D hv hA hij.symm t * g y)
  rw [map_smul, smul_eq_mul]
  change cotangentMellinWeight (u ν) t * nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (θ, y) J = _
  rw [hJ θ ⟨hθ.1.le, hθ.2.le⟩ y, hpoint t]
  exact mul_left_comm _ _ _

end Langlands.KazhdanPatterson
