import Langlands.Representation.RealReductive.CartanSegmentWeight
import Langlands.Representation.RealReductive.CartanSegmentCutoff
import Langlands.Representation.RealReductive.CartanConjugationSections

/-! # Localizing a Cartan term of the connected Weyl formula -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.QuotientIntegration
open Filter Set MeasureTheory MeasureTheory.Measure _root_.Topology
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {μ : Measure R.zeroGroup} {η : Measure (R.cartanSubgroup 𝔥)}
  {ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))}

/-- The absolute orbital bound in the Weyl formula implies integrability
of the complex Cartan term. -/
theorem integrable_cartanWeylTerm [IsMulRightInvariant η] [ConnectedSpace G] (hh : R.IsCartanSubalgebra 𝔥)
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ η ν) {f : R.zeroGroup → ℂ} (hf : Continuous f)
    (hi : Integrable (fun h : R.cartanSubgroup 𝔥 => |R.weylDiscriminant (h : G)| *
      ∫ q, ‖centralizingOrbitFunction (R.cartanSubgroup 𝔥) h.val f q‖ ∂ν) η) :
    Integrable (cartanWeylTerm 𝔥 ν f) η := by
  let H := R.cartanSubgroup 𝔥
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let : ν.Regular := hc.regular
  let F (z : H × LeftQuotient H) := centralizingOrbitFunction H z.1.val f z.2
  have hF : Continuous F := by
    apply (IsOpenQuotientMap.id.prodMap
      (leftQuotient_isOpenQuotientMap H)).isQuotientMap.continuous_iff.mpr
    have he : F ∘ Prod.map id (leftQuotientMap H) =
        fun z : H × R.zeroGroup => f (z.2⁻¹ * z.1.val * z.2) := by
      funext z
      have h : H ≤ Subgroup.centralizer {z.1.val} := fun _ hx =>
        Subgroup.mem_centralizer_singleton_iff.mpr
          (R.commute_of_mem_cartanSubgroup_of_connected hh hx z.1.property).eq
      exact centralizingOrbitFunction_mk h f _
    rw [he]
    fun_prop
  have hD : Continuous (fun h : H => (|R.weylDiscriminant (h : G)| : ℝ)) :=
    R.continuous_weylDiscriminant.abs.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hm : StronglyMeasurable (fun h : H => ∫ q, F (h,q) ∂ν) :=
    hF.stronglyMeasurable.integral_prod_right'
  refine hi.mono' ((Complex.continuous_ofReal.comp hD).stronglyMeasurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with h
  rw [cartanWeylTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)

/-- The smooth scalar bump on a Cartan after restriction of the ambient cutoff. -/
def cartanWindow (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (b : 𝔥 → ℝ) (χ : A → ℝ) (X : 𝔥) : ℂ :=
  (b X : ℂ) * (χ (NormedSpace.exp ((X : R.lieAlgebra) : A)) : ℂ)

theorem cartanSegmentWeight_eq (c : ℂ) (b : 𝔥 → ℝ) (χ : A → ℝ) (W : R.lieAlgebra → ℂ) :
    cartanSegmentWeight 𝔥 c b χ W = fun X => c * cartanWindow 𝔥 b χ X * W X := by
  funext X
  simp only [cartanSegmentWeight, cartanWindow, mul_assoc]

theorem cartanWindow_properties (b : ContDiffBump (0 : 𝔥)) {χ : A → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (h1 : χ =ᶠ[𝓝 1] 1) :
    ContDiff ℝ ∞ (cartanWindow 𝔥 b χ) ∧ HasCompactSupport (cartanWindow 𝔥 b χ) ∧
    tsupport (cartanWindow 𝔥 b χ) ⊆ tsupport b ∧ cartanWindow 𝔥 b χ =ᶠ[𝓝 0] 1 := by
  have he : cartanSegmentWeight 𝔥 1 b χ 1 = cartanWindow 𝔥 b χ := by
    simp [cartanSegmentWeight_eq]
  have hs := tsupport_cartanSegmentWeight (𝔥 := 𝔥) 1 b χ 1
  rw [he] at hs
  refine ⟨he ▸ contDiff_cartanSegmentWeight b.contDiff hχ contDiff_const 1,
    b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs, hs, ?_⟩
  have hE : Tendsto (fun X : 𝔥 => NormedSpace.exp ((X : R.lieAlgebra) : A)) (𝓝 0) (𝓝 1) := by
    have h := (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : A)).continuousAt.tendsto
    rw [NormedSpace.exp_zero] at h
    exact h.comp ((continuous_subtype_val.comp continuous_subtype_val).tendsto (0 : 𝔥))
  filter_upwards [b.eventuallyEq_one, h1.comp_tendsto hE] with X hb hx
  change χ (NormedSpace.exp ((X : R.lieAlgebra) : A)) = 1 at hx
  simp [cartanWindow,hb,hx]

/-- Prepare one Cartan term for a common ambient cutoff. The neighborhood
on the group is chosen before the cutoff, and the window before the test
function. The Lie algebra support may be restricted to any neighborhood. -/
theorem exists_cartanWindow [MeasurableSpace 𝔥] [BorelSpace 𝔥]
    (h₀ : R.zeroGroup = ⊤) (hh : R.IsThetaStableCartan 𝔥)
    {e : 𝔥 → R.cartanSubgroup 𝔥} (he : ∀ X, (e X).val = R.fullExp h₀ X)
    {U : Set 𝔥} (hu : IsOpen U) (h0 : 0 ∈ U) (hi : InjOn e U) {σ : Measure 𝔥}
    (hp : ∀ φ : R.cartanSubgroup 𝔥 → ℂ, Integrable φ η → (∀ y, y ∉ e '' U → φ y = 0) →
      IntegrableOn (φ ∘ e) U σ ∧ (∫ y, φ y ∂η) = ∫ X in U, φ (e X) ∂σ)
    (D : Set 𝔥) (hD : D ∈ 𝓝 0) :
    ∃ N ∈ 𝓝 (1 : R.cartanSubgroup 𝔥), ∀ χ : A → ℝ, ContDiff ℝ ∞ χ → χ =ᶠ[𝓝 1] 1 →
      tsupport χ ⊆ segmentLogDomain A → (∀ (a : A ≃ₐ[ℝ] A) y, χ (a y) = χ y) →
      (∀ h : R.cartanSubgroup 𝔥, R.descentVal h.val ∈ tsupport χ → h ∈ N) →
      ∃ a : 𝔥 → ℂ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ D ∧ a =ᶠ[𝓝 0] 1 ∧
        ∀ (W : R.lieAlgebra → ℂ), (∀ g X, W (R.adjoint g X) = W X) →
        ∀ (c : ℂ) (f : R.zeroGroup → ℂ),
        (∀ s, Integrable (cartanWeylTerm 𝔥 ν (R.segmentMultiplier h₀ χ (R.phaseFactor W s) * f)) η) →
        Integrable (fun X => c * a X * W X * R.weylOrbitalExp h₀ 𝔥 ν f X) σ ∧
        ∀ s, cartanQuadraticIntegral h₀ 𝔥 ν σ (fun X => c * a X * W X) f s =
          c * ∫ h, cartanWeylTerm 𝔥 ν (R.segmentMultiplier h₀ χ (R.phaseFactor W s) * f) h ∂η := by
  have hv : (fun X : 𝔥 => (X : R.lieAlgebra)) ⁻¹' R.segmentSource ∈ 𝓝 0 :=
    (R.isOpen_segmentSource.preimage continuous_subtype_val).mem_nhds R.zero_mem_segmentSource
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hD (inter_mem (hu.mem_nhds h0) hv))
  let b : ContDiffBump (0 : 𝔥) :=
    ⟨r/2/2, r/2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  have hs : tsupport b ⊆ Metric.ball (0 : 𝔥) r := by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hr)
  have hb : ∀ X ∈ tsupport b, X ∈ U ∧ (X : R.lieAlgebra) ∈ R.segmentSource :=
    fun _ hx => (hsub (hs hx)).2
  let B := {X : 𝔥 | b X = 1}
  have hB : B ∈ 𝓝 0 := b.eventuallyEq_one
  refine ⟨e '' B, cartan_image_mem_nhds_one h₀ hh he hB, ?_⟩
  intro χ hc h1 hχ hci hn
  have hn' : ∀ h : R.cartanSubgroup 𝔥, R.descentVal h.val ∈ tsupport χ →
      ∃ X ∈ U, b X = 1 ∧ e X = h := by
    intro h hh'
    obtain ⟨X,hX,rfl⟩ := hn h hh'
    change b X = 1 at hX
    exact ⟨X,(hb X (subset_tsupport b (show b X ≠ 0 from hX.symm ▸ one_ne_zero))).1,hX,rfl⟩
  obtain ⟨ha,hac,has,ha1⟩ := cartanWindow_properties b hc h1
  refine ⟨_,ha,hac,fun _ hx => (hsub (hs (has hx))).1,ha1,?_⟩
  intro W hW c f hf
  simpa only [cartanSegmentWeight_eq] using
    cartanSegmentWeight_integral he hi hu.measurableSet hp hb hn' hχ hci hW c f hf

end Langlands.RealReductive.RealReductiveGroup
