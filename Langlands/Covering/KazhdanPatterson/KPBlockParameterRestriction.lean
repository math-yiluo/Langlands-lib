import Langlands.Covering.KazhdanPatterson.KPInfiniteInducingScalar
import Langlands.Global.GeneralLinearResidualIntervalParameters

/-! # Rapid estimates on affine spaces of block parameters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
open MeasureTheory Topology

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis GeneralLinearResidual
open Langlands.TraceFormula.ArchimedeanUnitary

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group D]
  {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] in
private theorem bound_affine (L : E →ₗ[ℝ] V) (hi : Function.Injective L) (a : V) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 1 + ‖x‖ ≤ c * (1 + ‖a + L x‖) := by
  obtain ⟨M,hM⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let R := M.toContinuousLinearMap
  refine ⟨1 + ‖R a‖ + ‖R‖,by positivity,fun x => ?_⟩
  have he : R (L x) = x := LinearMap.congr_fun hM x
  have hx : x = R (a + L x) - R a := by rw [map_add,he,add_sub_cancel_left]
  calc
    1 + ‖x‖ ≤ 1 + (‖R (a + L x)‖ + ‖R a‖) := by
      exact add_le_add le_rfl ((congrArg norm hx).le.trans (norm_sub_le _ _))
    _ ≤ 1 + (‖R‖ * ‖a + L x‖ + ‖R a‖) := by gcongr; exact R.le_opNorm _
    _ ≤ _ := by nlinarith [norm_nonneg R, norm_nonneg (a + L x), mul_nonneg (norm_nonneg (R a)) (norm_nonneg (a + L x))]

/-- A single family of Hilbert–Schmidt estimates works on each affine
subspace, with new constants allowed to depend on the parametrization. -/
theorem kpRapidHilbertSchmidt_comp_affine {S : V → H →L[ℂ] H} (h : S ∈ kpRapidHilbertSchmidt V H)
    (L : E →ₗ[ℝ] V) (hi : Function.Injective L) (a : V) :
    (fun x => S (a + L x)) ∈ kpRapidHilbertSchmidt E H := by
  obtain ⟨c,hc,hb⟩ := bound_affine L hi a
  refine ⟨h.1.comp (continuous_const.add L.continuous_of_finiteDimensional), fun d q => ?_⟩
  obtain ⟨C,hC,hS⟩ := h.2 d q
  refine ⟨C * (c⁻¹) ^ (-(q : ℝ)),by positivity,fun x => ⟨(hS _).1,?_⟩⟩
  have hle : c⁻¹ * (1 + ‖x‖) ≤ 1 + ‖a + L x‖ := (inv_mul_le_iff₀ hc).mpr (hb x)
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ c⁻¹) (by positivity)]
  exact (hS _).2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by simp)) hC)

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  {m : Measure (InfiniteAdelicGL K n)} [m.IsHaarMeasure]
  {π : V → InfiniteAdelicGL K n →* H →L[ℂ] H} {hπ : ∀ ξ, IsUnitaryRepresentation (π ξ)}
  {τ : V → D →* H →L[ℂ] H} {U : Subgroup D}

theorem IsKPRapidAtLevel.comp_affine (h : IsKPRapidAtLevel m π hπ τ U)
    (L : E →ₗ[ℝ] V) (hi : Function.Injective L) (a : V) :
    IsKPRapidAtLevel m (fun x => π (a + L x)) (fun x => hπ (a + L x)) (fun x => τ (a + L x)) U :=
  fun f => kpRapidHilbertSchmidt_comp_affine (h f) L hi a

variable (B : BlockShape n)

local notation "A" => Fin B.length → ℝ
local notation "Z" => EuclideanSpace ℝ (Fin B.length)
local notation "Y" => MonoidHom.ker (kpInfiniteBlockHeight K B)

/-- The Fourier frequency attached to ordinary imaginary determinant exponents. -/
def kpBlockFourierFrequency : A →ₗ[ℝ] Z :=
  (-2 * Real.pi : ℝ)⁻¹ • (WithLp.linearEquiv 2 ℝ (Fin B.length → ℝ)).symm.toLinearMap

theorem kpBlockFourierFrequency_apply (a : A) (i : Fin B.length) :
    -2 * Real.pi * kpBlockFourierFrequency B a i = a i :=
  mul_inv_cancel_left₀ (by positivity) (a i)

/-- The full imaginary-parameter family has rapid estimates with the
ordinary determinant exponent convention. -/
theorem IsKPRapidAtLevel.of_normalizedBlocks {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    (ν : Measure (standardInfiniteCompact K n)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (ρ : B.parabolic (InfiniteAdeles K) →* F →L[ℂ] F)
    (π : A → InfiniteAdelicGL K n →* H →L[ℂ] H) (hπ : ∀ a, IsUnitaryRepresentation (π a))
    (τ : A → D →* H →L[ℂ] H) (U : Subgroup D)
    (J : H →L[ℂ] Lp F 2 ν) (R : Lp F 2 ν →L[ℂ] H)
    (hr : ∀ a w, (∀ u : U, τ a u w = w) → R (J w) = w)
    (hc : ∀ a g (u : U), π a g ∘L τ a u = τ a u ∘L π a g)
    (hn : ∀ (z : Y) w, ‖ρ z.val w‖ = ‖w‖) (hm : ∀ w, Continuous (fun z : Y => ρ z.val w))
    (ho : HasKPNormalizedBlockOrbits K B ν ρ π τ U J)
    (hs : FiniteDimensional ℂ F ∨ ∀ η : Measure Y, η.IsHaarMeasure →
      IsKPFibreSmoothing η (kpInductionFibreCoordinates (kpInfiniteBlockKernel K B)) (fun z => ρ z.val)) :
    IsKPRapidAtLevel m π hπ τ U := by
  let T : Z → A := fun ξ i => -2 * Real.pi * ξ i
  have h : IsKPRapidAtLevel m (π ∘ T) (fun ξ => hπ (T ξ)) (τ ∘ T) U :=
    of_infiniteBlocks K B m ν (kpInfiniteBlockHalf K B) (fun z => ρ z.val) (π ∘ T) (τ ∘ T) U J
      (fun ξ => hπ (T ξ)) R (fun ξ => hr (T ξ)) (fun ξ => hc (T ξ)) (smooth_kpInfiniteBlockHalf K B)
      hn hm (HasKPNormalizedBlockOrbits.fourier K B ν ρ π τ U J ho) hs
  let L := kpBlockFourierFrequency B
  have he (a : A) : T (0 + L a) = a := by
    rw [zero_add]
    funext i
    exact kpBlockFourierFrequency_apply B a i
  have hi : Function.Injective L := by
    intro a b hab
    exact (he a).symm.trans (by rw [hab,he])
  have pull (P : A → A) (hP : P = id) (hp : IsKPRapidAtLevel m (π ∘ P) (fun ξ => hπ (P ξ)) (τ ∘ P) U) :
      IsKPRapidAtLevel m π hπ τ U := by subst P; exact hp
  exact pull (fun x => T (0 + L x)) (funext he) (h.comp_affine L hi 0)

/-- Fix the central parameter by translating the subspace where the
block-size-weighted sum of shifts vanishes. -/
theorem IsKPRapidAtLevel.fixedCentre {π : A → InfiniteAdelicGL K n →* H →L[ℂ] H}
    {hπ : ∀ a, IsUnitaryRepresentation (π a)} {τ : A → D →* H →L[ℂ] H}
    (h : IsKPRapidAtLevel m π hπ τ U) (a : A) :
    IsKPRapidAtLevel m (fun x : IntervalCentreSpace (fun _ => 1) B.size => π (a + x.val))
      (fun x => hπ (a + x.val)) (fun x => τ (a + x.val)) U :=
  h.comp_affine (IntervalCentreSpace (fun _ => 1) B.size).subtype Subtype.val_injective a

end Langlands.KazhdanPatterson
