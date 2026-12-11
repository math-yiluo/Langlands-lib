import Langlands.Representation.RealReductive.CartanPairingIntegrability
import Langlands.Representation.RealReductive.RegularHaar

/-! # From a normalized orbital bound to Cartan power decay -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory
open private conjSubalgebra_mul from Langlands.Representation.RealReductive.CartanFrameCompact

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Integrability on every regular θ-stable Cartan stratum gives integrability on `⁰G`. -/
theorem integrable_of_cartanRegularConjugates (hR : R.IsConnectedRealPoints)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {F : R.zeroGroup → ℂ}
    (hF : ∀ 𝔥, R.IsThetaStableCartan 𝔥 → IntegrableOn F (R.cartanRegularConjugates 𝔥) μ) :
    Integrable F μ := by
  classical
  let hI := connectedRealPointsInnerType A G R hR
  obtain ⟨S, hS, hRep⟩ := R.exists_finset_cartanSubalgebra_conj hI
  choose a ha using fun i : S => R.exists_thetaStableCartan_conj hI (hS i.1 i.2)
  let b (i : S) := R.conjSubalgebra (a i : G) (i : LieSubalgebra ℝ R.lieAlgebra)
  have hCover := R.iUnion_cartanRegularConjugates hR b (by
    intro 𝔨 h𝔨
    obtain ⟨j, hj, g, hg⟩ := hRep 𝔨 h𝔨
    let i : S := ⟨j, hj⟩
    refine ⟨i, a i * g, ?_⟩
    rw [← R.cartanSubgroup_conjSubalgebra, Subgroup.coe_mul, conjSubalgebra_mul R, hg])
  have hInt : IntegrableOn F (⋃ i, R.cartanRegularConjugates (b i)) μ :=
    integrableOn_finite_iUnion.mpr fun i => hF (b i) (ha i)
  rw [hCover] at hInt
  have hFull : μ.restrict {g : R.zeroGroup | R.IsRegular (g : G)} = μ :=
    Measure.restrict_eq_self_of_ae_mem (R.ae_isRegular_zeroGroup hR μ)
  rwa [IntegrableOn, hFull] at hInt

/-- A uniform normalized orbital bound for a weight gives power decay for any continuous
function dominated by that weight times an inverse power of one plus the Cartan length.
The comparison uses a lower bound for the length along a Cartan orbit. -/
theorem orbitalDecay_of_normalizedAbsoluteCartanOrbitalIntegral_le
    (hR : R.IsConnectedRealPoints) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    {f W : R.zeroGroup → ℂ} (hf : Continuous f)
    {C L K decay : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (hDecay : 0 ≤ decay)
    (hLen : ∀ (s : R.cartanSubgroup 𝔥) (x : R.zeroGroup), R.IsRegular (s : G) →
      1 + R.cartanLength (s : G) ≤ L * (1 + R.cartanLength (↑(x⁻¹ * (s : R.zeroGroup) * x) : G)))
    (hDom : ∀ g, ‖f g‖ ≤ C * (1 + R.cartanLength (g : G)) ^ (-decay) * ‖W g‖)
    (hWeight : ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
      Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup) W) ν ∧
      R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν W s ≤ K)
    (s : R.cartanSubgroup 𝔥) (hs : R.IsRegular (s : G)) :
    Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup) f) ν ∧
      R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν f s ≤
        C * L ^ decay * K * (1 + R.cartanLength (s : G)) ^ (-decay) := by
  let H := R.cartanSubgroup 𝔥
  let orbit (F : R.zeroGroup → ℂ) := centralizingOrbitFunction H (s : R.zeroGroup) F
  let a := 1 + R.cartanLength (s : G)
  let c := C * L ^ decay * a ^ (-decay)
  have ha : 0 < a := by
    dsimp [a]
    linarith [R.cartanLength_nonneg (s : G)]
  have hc : 0 ≤ c :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg ha.le _)
  have hCentral : H ≤ Subgroup.centralizer {(s : R.zeroGroup)} :=
    fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR h𝔥 hx s.property).eq
  have hOrbitEq (F : R.zeroGroup → ℂ) (q : LeftQuotient H) :
      orbit F q = F (R.cartanConjOrbit hR h𝔥 (q, s)) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change centralizingOrbitFunction H (s : R.zeroGroup) F (Quotient.mk _ x) = _
    rw [centralizingOrbitFunction_mk hCentral F x, R.cartanConjOrbit_mk hR h𝔥 x s]
  have hMeas : AEStronglyMeasurable (orbit f) ν := by
    have hCont : Continuous (fun q : LeftQuotient H => f (R.cartanConjOrbit hR h𝔥 (q, s))) :=
      hf.comp ((R.continuous_cartanConjOrbit hR h𝔥).comp
        (continuous_id.prodMk continuous_const))
    exact hCont.aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun q => (hOrbitEq f q).symm)
  have hBound (q : LeftQuotient H) : ‖orbit f q‖ ≤ c * ‖orbit W q‖ := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    let g : R.zeroGroup := x⁻¹ * (s : R.zeroGroup) * x
    have hBase : a / L ≤ 1 + R.cartanLength (g : G) := by
      rw [div_le_iff₀ hL, mul_comm]
      exact hLen s x hs
    have hPow := Real.rpow_le_rpow_of_nonpos (div_pos ha hL) hBase (neg_nonpos.mpr hDecay)
    rw [Real.div_rpow ha.le hL.le, div_eq_mul_inv, ← Real.rpow_neg hL.le, neg_neg, mul_comm] at hPow
    rw [hOrbitEq, hOrbitEq]
    change ‖f (R.cartanConjOrbit hR h𝔥 (Quotient.mk _ x, s))‖ ≤
      c * ‖W (R.cartanConjOrbit hR h𝔥 (Quotient.mk _ x, s))‖
    rw [R.cartanConjOrbit_mk hR h𝔥 x s]
    change ‖f g‖ ≤ c * ‖W g‖
    calc
      _ ≤ C * (1 + R.cartanLength (g : G)) ^ (-decay) * ‖W g‖ := hDom g
      _ ≤ c * ‖W g‖ := by
        rw [show c = C * (L ^ decay * a ^ (-decay)) by simp only [c, mul_assoc]]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC) (norm_nonneg _)
  obtain ⟨hIntW, hKW⟩ := hWeight s hs
  have hIntMajor := hIntW.norm.const_mul c
  have hIntF := hIntMajor.mono' hMeas (Filter.Eventually.of_forall hBound)
  have hIntegral := integral_mono hIntF.norm hIntMajor hBound
  rw [integral_const_mul] at hIntegral
  refine ⟨hIntF, ?_⟩
  let d := Real.sqrt |R.weylDiscriminant (s : G)|
  calc
    _ = d * ∫ q, ‖orbit f q‖ ∂ν := rfl
    _ ≤ d * (c * ∫ q, ‖orbit W q‖ ∂ν) :=
      mul_le_mul_of_nonneg_left hIntegral (Real.sqrt_nonneg _)
    _ = c * R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν W s := by
      rw [normalizedAbsoluteCartanOrbitalIntegral, mul_left_comm]
    _ ≤ c * K := mul_le_mul_of_nonneg_left hKW hc
    _ = _ := by dsimp only [c, a]; ring

end Langlands.RealReductive.RealReductiveGroup
