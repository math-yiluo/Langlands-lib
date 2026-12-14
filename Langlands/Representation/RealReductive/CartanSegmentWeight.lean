import Langlands.Representation.RealReductive.CartanWeylSubgroup
import Langlands.Representation.RealReductive.CartanQuadraticApproximation
import Langlands.Representation.RealReductive.SegmentQuadraticIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Cartan weights for localized Weyl integrals -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.LinearLieGroup Langlands.QuotientIntegration
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

open private isExpLieAlgebra_cartanUnits from Langlands.Representation.RealReductive.CartanWeylSubgroup

/-- The exponential image of any Cartan neighborhood of zero contains a
neighborhood of one, in the full group setting. -/
theorem cartan_image_mem_nhds_one (h₀ : R.zeroGroup = ⊤) (hh : R.IsThetaStableCartan 𝔥)
    {e : 𝔥 → R.cartanSubgroup 𝔥} (he : ∀ X, (e X).val = R.fullExp h₀ X)
    {B : Set 𝔥} (hB : B ∈ 𝓝 0) : e '' B ∈ 𝓝 1 := by
  obtain ⟨r,hr,hB'⟩ := Metric.mem_nhds_iff.mp hB
  let hc := isExpLieAlgebra_cartanUnits R hh.1
  let V := hc.nhd ∩ Metric.ball (0 : A) r
  have hV : IsOpen V := hc.isOpen_nhd.inter Metric.isOpen_ball
  have hv : V ⊆ (expPartialHomeomorph A).source := inter_subset_left.trans hc.nhd_subset
  let J (h : R.cartanSubgroup 𝔥) := R.descentVal h.val
  have hJ : Continuous J := R.continuous_descentVal.comp continuous_subtype_val
  have ho := ((expPartialHomeomorph A).isOpen_image_of_subset_source hV hv).preimage hJ
  have h1 : (1 : R.cartanSubgroup 𝔥) ∈ J ⁻¹' (expPartialHomeomorph A '' V) := by
    refine ⟨0,⟨hc.zero_mem_nhd,Metric.mem_ball_self hr⟩,?_⟩
    change NormedSpace.exp (0 : A) = (R.zeroGroupToUnits 1 : A)
    simp
  apply mem_of_superset (ho.mem_nhds h1)
  rintro h ⟨Z,hZ,hz⟩
  have heq : expUnit A Z = R.toUnits (h : G) := Units.ext hz
  have hz' := hc.mem_of_mem_nhd hZ.1 (show expUnit A Z ∈ R.cartanUnitsSubgroup 𝔥 from
    ⟨h,heq.symm⟩)
  obtain ⟨X,hX,rfl⟩ := hz'
  let Y : 𝔥 := ⟨R.zeroLieAlgebraInclusion X,hX⟩
  refine ⟨Y,hB' hZ.2,Subtype.ext ?_⟩
  rw [he]
  exact Subtype.ext (R.toUnits_injective ((R.toUnits_exp Y).trans heq))

/-- The Cartan weight includes a scalar such as the inverse order of the
Weyl group, a chart bump, the common cutoff, and the invariant weight. -/
def cartanSegmentWeight (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (c : ℂ) (b : 𝔥 → ℝ)
    (χ : A → ℝ) (W : R.lieAlgebra → ℂ) (X : 𝔥) : ℂ :=
  c * (b X : ℂ) * (χ (NormedSpace.exp ((X : R.lieAlgebra) : A)) : ℂ) * W X

theorem contDiff_cartanSegmentWeight {χ : A → ℝ} {W : R.lieAlgebra → ℂ}
    {b : 𝔥 → ℝ} (hb : ContDiff ℝ ∞ b) (hχ : ContDiff ℝ ∞ χ) (hW : ContDiff ℝ ∞ W) (c : ℂ) :
    ContDiff ℝ ∞ (cartanSegmentWeight 𝔥 c b χ W) := by
  have ha : ContDiff ℝ ∞ (NormedSpace.exp : A → A) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hi := 𝔥.toSubmodule.subtypeL.contDiff (n := ∞)
  have h := hχ.comp (ha.comp (R.lieAlgebra.toSubmodule.subtypeL.contDiff.comp hi))
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hb)).mul
    (Complex.ofRealCLM.contDiff.comp h)).mul (hW.comp hi)

theorem tsupport_cartanSegmentWeight (c : ℂ) (b : 𝔥 → ℝ) (χ : A → ℝ) (W : R.lieAlgebra → ℂ) :
    tsupport (cartanSegmentWeight 𝔥 c b χ W) ⊆ tsupport b := by
  refine closure_mono fun x hx => ?_
  change b x ≠ 0
  intro h
  exact hx (by simp [cartanSegmentWeight,h])

/-- The discriminant times an orbital integral, as a function on the Cartan subgroup. -/
def cartanWeylTerm (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (h : R.cartanSubgroup 𝔥) : ℂ :=
  (|R.weylDiscriminant (h : G)| : ℝ) * cartanOrbitalIntegral 𝔥 ν h.val f

theorem cartanWeylTerm_mul (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    {M : R.zeroGroup → ℂ} (hM : ∀ x g, M (x⁻¹ * g * x) = M g)
    (f : R.zeroGroup → ℂ) (h : R.cartanSubgroup 𝔥) :
    cartanWeylTerm 𝔥 ν (M * f) h = M h.val * cartanWeylTerm 𝔥 ν f h := by
  have he : centralizingOrbitFunction (R.cartanSubgroup 𝔥) h.val (M * f) =
      fun q => M h.val * centralizingOrbitFunction (R.cartanSubgroup 𝔥) h.val f q := by
    by_cases hc : R.cartanSubgroup 𝔥 ≤ Subgroup.centralizer {h.val}
    · funext q
      induction q using Quotient.inductionOn with
      | _ x => rw [centralizingOrbitFunction_mk hc, centralizingOrbitFunction_mk hc, Pi.mul_apply, hM]
    · funext q
      simp [centralizingOrbitFunction,hc]
  unfold cartanWeylTerm cartanOrbitalIntegral
  rw [he, integral_const_mul, mul_left_comm]

variable {h₀ : R.zeroGroup = ⊤} {e : 𝔥 → R.cartanSubgroup 𝔥}
  {U : Set 𝔥} {b : 𝔥 → ℝ} {χ : A → ℝ} {W : R.lieAlgebra → ℂ}
  {η : Measure (R.cartanSubgroup 𝔥)} {ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))}

/-- The extra bump confines the integral to a single chart. Its value is one
wherever the ambient cutoff contributes in that chart. -/
theorem cartanSegmentWeight_identity
    (he : ∀ X, (e X).val = R.fullExp h₀ X) (hi : InjOn e U)
    (hb : ∀ X ∈ tsupport b, X ∈ U ∧ (X : R.lieAlgebra) ∈ R.segmentSource)
    (hn : ∀ h : R.cartanSubgroup 𝔥, R.descentVal h.val ∈ tsupport χ →
      ∃ X ∈ U, b X = 1 ∧ e X = h)
    (hχ : tsupport χ ⊆ segmentLogDomain A) (hci : ∀ (a : A ≃ₐ[ℝ] A) y, χ (a y) = χ y)
    (hW : ∀ g X, W (R.adjoint g X) = W X) (c : ℂ) (f : R.zeroGroup → ℂ) (s : ℝ) :
    let M := R.segmentMultiplier h₀ χ (R.phaseFactor W s)
    (∀ y, y ∉ e '' U → cartanWeylTerm 𝔥 ν (M * f) y = 0) ∧
    (fun X => Complex.exp (Complex.I * ((R.compactCartanPhase 𝔥 X X / s^2 : ℝ) : ℂ)) *
      (cartanSegmentWeight 𝔥 c b χ W X * R.weylOrbitalExp h₀ 𝔥 ν f X)) =
      fun X => c * U.indicator (cartanWeylTerm 𝔥 ν (M * f) ∘ e) X := by
  intro M
  have hM : ∀ x g, M (x⁻¹ * g * x) = M g :=
    R.segmentMultiplier_conj h₀ hci (R.phaseFactor_adjoint hW s)
  have hs (y : R.cartanSubgroup 𝔥) (hy : M y.val ≠ 0) :=
    hn y (R.tsupport_segmentMultiplier h₀ hχ _ (subset_tsupport M hy)).1
  constructor
  · intro y hy
    have hz : M y.val = 0 := by
      by_contra h
      obtain ⟨X,hX,_,hx⟩ := hs y h
      exact hy ⟨X,hX,hx⟩
    rw [cartanWeylTerm_mul ν hM, hz, zero_mul]
  funext X
  by_cases hx : X ∈ tsupport b
  · obtain ⟨hu,hv⟩ := hb X hx
    have hmul : (b X : ℂ) * M (e X).val = M (e X).val := by
      by_cases h : M (e X).val = 0
      · rw [h, mul_zero]
      obtain ⟨Y,hY,hy,hxy⟩ := hs _ h
      rw [← hi hY hu hxy, hy, Complex.ofReal_one, one_mul]
    rw [indicator_of_mem hu, Function.comp_apply, cartanWeylTerm_mul ν hM, ← hmul,
      cartanWeylTerm, he]
    unfold M
    rw [R.segmentMultiplier_fullExp h₀ χ _ hv]
    have he' : (R.fullExp h₀ X : G) = R.exp X := rfl
    simp only [phaseFactor, cartanSegmentWeight, weylOrbitalExp, he']
    change Complex.exp (Complex.I * ((R.groupPhase X X / s^2 : ℝ) : ℂ)) * _ = _
    ring
  · rw [cartanSegmentWeight, image_eq_zero_of_notMem_tsupport hx]
    by_cases hu : X ∈ U
    · have hz : M (e X).val = 0 := by
        by_contra h
        obtain ⟨Y,hY,hy,hxy⟩ := hs _ h
        have hz := image_eq_zero_of_notMem_tsupport hx
        rw [hi hY hu hxy,hz] at hy
        exact zero_ne_one hy
      rw [indicator_of_mem hu, Function.comp_apply, cartanWeylTerm_mul ν hM, hz]
      simp
    · rw [indicator_of_notMem hu]
      simp

/-- Transfer a localized Weyl term on a Cartan subgroup to a quadratic
integral on its algebra. Evaluation at parameter zero gives integrability
of the amplitude itself. -/
theorem cartanSegmentWeight_integral [MeasurableSpace 𝔥] {σ : Measure 𝔥}
    (he : ∀ X, (e X).val = R.fullExp h₀ X) (hi : InjOn e U) (hu : MeasurableSet U)
    (hp : ∀ φ : R.cartanSubgroup 𝔥 → ℂ, Integrable φ η → (∀ y, y ∉ e '' U → φ y = 0) →
      IntegrableOn (φ ∘ e) U σ ∧ (∫ y, φ y ∂η) = ∫ X in U, φ (e X) ∂σ)
    (hb : ∀ X ∈ tsupport b, X ∈ U ∧ (X : R.lieAlgebra) ∈ R.segmentSource)
    (hn : ∀ h : R.cartanSubgroup 𝔥, R.descentVal h.val ∈ tsupport χ →
      ∃ X ∈ U, b X = 1 ∧ e X = h)
    (hχ : tsupport χ ⊆ segmentLogDomain A) (hci : ∀ (a : A ≃ₐ[ℝ] A) y, χ (a y) = χ y)
    (hW : ∀ g X, W (R.adjoint g X) = W X) (c : ℂ) (f : R.zeroGroup → ℂ)
    (hf : ∀ s, Integrable (cartanWeylTerm 𝔥 ν
      (R.segmentMultiplier h₀ χ (R.phaseFactor W s) * f)) η) :
    Integrable (fun X => cartanSegmentWeight 𝔥 c b χ W X * R.weylOrbitalExp h₀ 𝔥 ν f X) σ ∧
      ∀ s, cartanQuadraticIntegral h₀ 𝔥 ν σ (cartanSegmentWeight 𝔥 c b χ W) f s =
        c * ∫ h, cartanWeylTerm 𝔥 ν (R.segmentMultiplier h₀ χ (R.phaseFactor W s) * f) h ∂η := by
  have hw := cartanSegmentWeight_identity (ν := ν) he hi hb hn hχ hci hW c f
  constructor
  · have hm := ((hp _ (hf 0) (hw 0).1).1.integrable_indicator hu).const_mul c
    rw [← (hw 0).2] at hm
    simpa using hm
  · intro s
    rw [cartanQuadraticIntegral, quadraticIntegral, (hw s).2, integral_const_mul,
      integral_indicator hu, (hp _ (hf s) (hw s).1).2]
    rfl

end Langlands.RealReductive.RealReductiveGroup
