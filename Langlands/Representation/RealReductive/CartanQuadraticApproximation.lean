import Langlands.Analysis.CutoffDerivativeConvergence
import Langlands.Representation.RealReductive.CartanQuadraticCone
import Langlands.Representation.RealReductive.CuspidalSplitOrbital
import Langlands.Representation.RealReductive.LocalCartanOrbitalContinuityStatement

/-! # Cutoff orbital integrals in the quadratic comparison -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Filter
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {η : Measure (R.cartanSubgroup 𝔥)} [η.IsHaarMeasure] [IsMulRightInvariant η]
  {ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))}

/-- The full exponential lies in the centralizer on a Cartan algebra. -/
theorem fullExp_mem_cartanSubgroup (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsCartanSubalgebra 𝔥) (X : 𝔥) : R.fullExp h₀ X ∈ R.cartanSubgroup 𝔥 := by
  intro Y hY
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  change Commute ((R.toUnits (R.exp X)) : A) (Y : A)
  rw [R.coe_toUnits_exp]
  exact (R.commute_of_mem_cartan hh X.2 hY).exp_left

/-- The discriminant kills the singular points, so split vanishing applies
to the full Weyl integrand at every point of the Cartan algebra. -/
theorem HasVanishingSplitOrbitalIntegrals.weylOrbitalExp_eq_zero
    {f : R.zeroGroup → ℂ} (hf : R.HasVanishingSplitOrbitalIntegrals f) (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan 𝔥) (hr : 0 < R.splitRank 𝔥)
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ η ν) (X : 𝔥) :
    R.weylOrbitalExp h₀ 𝔥 ν f X = 0 := by
  unfold weylOrbitalExp
  by_cases hx : R.IsRegular (R.exp X)
  · exact mul_eq_zero_of_right _ (hf 𝔥 hh hr μ η ν hc
      ⟨_,fullExp_mem_cartanSubgroup h₀ hh.1 X⟩ hx)
  · simp [show R.weylDiscriminant (R.exp X) = 0 from not_ne_iff.mp hx]

/-- The quadratic integral with a fixed Cartan cutoff applied to the Weyl
integrand of a test function. -/
def cartanQuadraticIntegral (h₀ : R.zeroGroup = ⊤) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) [MeasurableSpace 𝔥]
    (σ : Measure 𝔥) (w : 𝔥 → ℂ) (f : R.zeroGroup → ℂ) : ℝ → ℂ :=
  quadraticIntegral σ (R.compactCartanPhase 𝔥) (fun X => w X * R.weylOrbitalExp h₀ 𝔥 ν f X)

theorem HasVanishingSplitOrbitalIntegrals.cartanQuadraticIntegral_eq_zero
    {f : R.zeroGroup → ℂ} (hf : R.HasVanishingSplitOrbitalIntegrals f) (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan 𝔥) (hr : 0 < R.splitRank 𝔥)
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ η ν) [MeasurableSpace 𝔥]
    (σ : Measure 𝔥) (w : 𝔥 → ℂ) : cartanQuadraticIntegral h₀ 𝔥 ν σ w f = 0 := by
  funext t
  simp [cartanQuadraticIntegral, quadraticIntegral, hf.weylOrbitalExp_eq_zero h₀ hh hr hc]

theorem cartanQuadraticIntegral_sub (h₀ : R.zeroGroup = ⊤)
    [MeasurableSpace 𝔥] [BorelSpace 𝔥] (σ : Measure 𝔥) (w : 𝔥 → ℂ)
    {f g : R.zeroGroup → ℂ}
    (hg : Integrable (fun X => w X * R.weylOrbitalExp h₀ 𝔥 ν g X) σ)
    (hf : Integrable (fun X => w X * R.weylOrbitalExp h₀ 𝔥 ν f X) σ) :
    cartanQuadraticIntegral h₀ 𝔥 ν σ w g - cartanQuadraticIntegral h₀ 𝔥 ν σ w f =
      quadraticIntegral σ (R.compactCartanPhase 𝔥) (fun X => w X *
        (R.weylOrbitalExp h₀ 𝔥 ν g X - R.weylOrbitalExp h₀ 𝔥 ν f X)) := by
  funext t
  let B := R.compactCartanPhase 𝔥
  let P (x : 𝔥) := Complex.exp (Complex.I * ((B x x / t^2 : ℝ) : ℂ))
  have hP : Continuous P := by
    have hb : Continuous (fun x => B x x) := B.toContinuousBilinearMap.continuous.clm_apply continuous_id
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (hb.div_const _))).cexp
  have h1 : ∀ᵐ x ∂σ, ‖P x‖ ≤ 1 := Eventually.of_forall fun x =>
    (Complex.norm_exp_I_mul_ofReal _).le
  simp only [Pi.sub_apply, cartanQuadraticIntegral, quadraticIntegral, mul_sub]
  exact (integral_sub (hg.bdd_mul hP.aestronglyMeasurable h1)
    (hf.bdd_mul hP.aestronglyMeasurable h1)).symm

/-- The local continuity hypothesis gives a common neighborhood for every
smooth cutoff and every Schwartz approximation sequence. -/
theorem exists_cartanQuadraticError (hl : LocalCartanOrbitalContinuityStatement R)
    (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hG : ConnectedSpace G)
    (hh : R.IsThetaStableCartan 𝔥) (hc : IsCompatible (R.cartanSubgroup 𝔥) μ η ν) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ [MeasurableSpace 𝔥] [BorelSpace 𝔥] (σ : Measure 𝔥) [σ.IsAddHaarMeasure]
      (w : 𝔥 → ℂ), ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ {X | ‖X‖ < δ} →
    ∀ (d : R.IwasawaCoordinates) (f : R.zeroGroup → ℂ), R.schwartzSpace d f →
    ∀ (g : ℕ → R.zeroGroup → ℂ), (∀ k, R.schwartzSpace d (g k)) →
      (∀ l r s, Tendsto (fun k => schwartzDerivativeSeminorm d l r s (f - g k)) atTop (𝓝 0)) →
    (∀ k, Integrable (fun X => w X * R.weylOrbitalExp h₀ 𝔥 ν (g k) X) σ) →
    Integrable (fun X => w X * R.weylOrbitalExp h₀ 𝔥 ν f X) σ →
    IsQuadraticError.{u} (LieAlgebra.rank ℝ R.lieAlgebra) (fun k =>
      cartanQuadraticIntegral h₀ 𝔥 ν σ w (g k) - cartanQuadraticIntegral h₀ 𝔥 ν σ w f) := by
  obtain ⟨δ,hδ,he⟩ := hl hI h₀ hG 𝔥 hh μ η ν hc
  refine ⟨δ,hδ,?_⟩
  intro _ _ σ _ w hw hcw hsw d f hf g hg hlim hgi hfi
  simp only [fun k => cartanQuadraticIntegral_sub h₀ σ w (hgi k) hfi]
  let D := fun k => R.weylOrbitalExp h₀ 𝔥 ν (g k) - R.weylOrbitalExp h₀ 𝔥 ν f
  let U := {X : 𝔥 | ‖X‖ < δ}
  let S := {X : 𝔥 | R.IsRegularElement 𝔥 X}
  obtain ⟨hsm,hb⟩ := he d f hf g hg hlim
  have hD : VanishingDerivativesOn D (U ∩ S) := by
    intro N ε hε
    filter_upwards [hb N ε hε] with k hk
    exact fun j hj x hx => hk j hj x hx.1 hx.2
  obtain ⟨ha,hv⟩ := hD.cutoff (isOpen_lt continuous_norm continuous_const)
    (isOpen_isRegularElement hh.1) hw hcw hsw hsm
  apply isQuadraticError_cartan hh σ (fun k x => w x * D k x) δ hδ _ ha hv
  intro k x hx
  have hz : w x = 0 := by
    by_contra hn
    exact (not_lt.mpr hx) (hsw (subset_tsupport _ hn))
  rw [hz, zero_mul]

end Langlands.RealReductive.RealReductiveGroup
