import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Covering.KazhdanPatterson.KPRealRotationContinuation
import Langlands.Covering.KazhdanPatterson.KPArchimedeanSliceCompactFinite

/-! # Finite rotation spans and the real angle inverse -/

noncomputable section

open MeasureTheory Set
open scoped Real Topology ContDiff

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

local notation "R" => KPRealRotationCircle
local notation "rotSpan" => (fun F : C(R, ℂ) => Submodule.span ℂ
  (Set.range fun a : R => kpRealRotationTranslate a F))

/-- Continuation preserves every closed subspace containing the translates of the amplitude. -/
theorem kpRealRotationNormalizedAngle_mem (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R)))
    (B : Submodule ℂ C(R, ℂ)) (hB : IsClosed (B : Set C(R, ℂ)))
    (hspan : ∀ a, kpRealRotationTranslate a F ∈ B)
    {u : ℂ} (hu : -(1 / 2 : ℝ) < u.re) : kpRealRotationNormalizedAngle δ F u ∈ B := by
  let : IsClosed (B : Set C(R, ℂ)) := hB
  let A := kpRealRotationNormalizedAngle δ F
  have hd : DifferentiableOn ℂ (B.mkQL ∘ A) {v | -(1 / 2 : ℝ) < v.re} :=
    B.mkQL.differentiable.comp_differentiableOn (differentiableOn_kpRealRotationNormalizedAngle δ hF)
  have hopen : IsOpen {v : ℂ | -(1 / 2 : ℝ) < v.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {v : ℂ | -(1 / 2 : ℝ) < v.re} :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _).isPreconnected
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change (B.mkQL ∘ A) u = (fun _ : ℂ => (0 : C(R, ℂ) ⧸ B)) u
  refine (hd.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (differentiableOn_const _ |>.analyticOnNhd hopen) hpre (z₀ := 1) (by norm_num) ?_ hu
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℂ) ∈ {v : ℂ | (0 : ℝ) < v.re} by norm_num)] with v hv
  change 0 < v.re at hv
  have hγ : gammaReal.denominator (1 + 2 * v) ≠ 0 := by
    apply inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  apply (Submodule.Quotient.mk_eq_zero B).mpr
  apply (B.smul_mem_iff hγ).mp
  rw [kpRealRotationNormalizedAngle_spec δ hF hv]
  apply B.smul_mem
  let f := angleIntegrand (fun θ : ℝ => kpRealRotationTranslate ((θ + δ : ℝ) : R) F) v
  by_cases hi : IntegrableOn f (Ioo 0 π)
  · exact NormalizedAverage.integral_mem_of_isClosed B hB hi
      (fun θ => B.smul_mem _ (hspan _))
  · rw [integral_undef hi]
    exact B.zero_mem

/-- A finite-dimensional translation span gives the regularity needed to invert
on the double circle, throughout the common strip. -/
def KPRealRotationFiniteSpanStatement : Prop :=
  ∀ (δ : ℝ) (F : C(R, ℂ)), ContDiff ℝ 1 (fun t : ℝ => F (t : R)) →
    FiniteDimensional ℂ (rotSpan F) → ∀ u : ℂ, -(1 / 2 : ℝ) < u.re →
    ContDiff ℝ 1 (fun t : ℝ => kpRealRotationNormalizedAngle δ F u (t : R)) ∧
      (kpRealRotationTranslate ((2 * π : ℝ) : R) F = -F → u.re < 1 / 2 →
        kpRealRotationNormalizedAngle (-π - δ) (kpRealRotationNormalizedAngle δ F u) (-u) =
          (2 : ℂ) • F)

theorem kpRealRotationFiniteSpan : KPRealRotationFiniteSpanStatement := by
  intro δ F hF hfin u hu
  let B := rotSpan F
  have hmem := kpRealRotationNormalizedAngle_mem δ hF B B.closed_of_finiteDimensional
    (fun a => Submodule.subset_span ⟨a, rfl⟩) hu
  have hs : ContDiff ℝ 1 (fun t : ℝ => kpRealRotationNormalizedAngle δ F u (t : R)) := by
    refine Submodule.span_induction (p := fun G _ => ContDiff ℝ 1 (fun t : ℝ => G (t : R)))
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with
      | _ a =>
        simp only [kpRealRotationTranslate_apply, ← AddCircle.coe_add]
        exact hF.comp (contDiff_const.add contDiff_id)
    · exact contDiff_const
    · intro _ _ _ _ h₁ h₂
      exact h₁.add h₂
    · intro z G _ hG
      exact contDiff_const.smul hG
  exact ⟨hs, fun ha hr => kpRealRotationNormalizedAngle_opposite δ hF ha hu hr hs⟩


open Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic Langlands.Archimedean Langlands.GeneralLinear

/-- The double-circle amplitude of a compact-finite section has finite-dimensional
translation span whenever the component of the base point at the real place is compact. -/
theorem finiteDimensional_kpRealRotationTranslate
    {K E : Type*} [Field K] [NumberField K] [Group E] {r : ℕ}
    {p : E →* AdelicGL K r} (P : ArchimedeanPlaceModel K ℝ) (i : ℕ)
    {k : ℝ → E} (hk : ∀ s t, k (s + t) = k s * k t)
    (hproj : ∀ t, p (k t) = P.inclusion r (blockRotation r i t))
    {g : E} (hg : P.component (p g) ∈ unitaryCompact ℝ r)
    {f : E → ℂ} (hf : IsInfiniteCompactFinite p f)
    {F : C(R, ℂ)} (hF : ∀ t : ℝ, F (t : R) = f (k t * g)) :
    FiniteDimensional ℂ (rotSpan F) := by
  let C := infiniteCompactPreimage p
  let W := FiniteVectors.orbitSpan ((Whittaker.rightTranslation ℂ E).comp C.subtype) f
  let : FiniteDimensional ℂ W := hf
  let L : (E → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun := fun h a => h (k a * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J : C(R, ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun := fun G a => G (a : R)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hJ : Function.Injective J := by
    intro G H h
    ext a
    induction a using QuotientAddGroup.induction_on with
    | _ a => exact congrFun h a
  suffices hh : rotSpan F ≤ (W.map L).comap J by
    let T := (J.comp (rotSpan F).subtype).codRestrict (W.map L) (fun y => hh y.property)
    exact FiniteDimensional.of_injective T (fun _ _ h => Subtype.ext (hJ (congrArg Subtype.val h)))
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  induction a using QuotientAddGroup.induction_on with
  | _ a =>
    let t := P.component (p g)
    let z := P.offPlace (p g)
    let b := t⁻¹ * blockRotation r i a * t
    let h := g⁻¹ * k a * g
    have hb : b ∈ unitaryCompact ℝ r :=
      mul_mem (mul_mem (inv_mem hg) (blockRotation_mem_unitaryCompact r i a)) hg
    have he : P.inclusion r t * z = p g := P.inclusion_mul_offPlace (p g)
    have hp : p h = P.inclusion r b := by
      calc
        p h = (p g)⁻¹ * P.inclusion r (blockRotation r i a) * p g := by simp [h, hproj]
        _ = z⁻¹ * P.inclusion r b * z := by
          rw [← he, mul_inv_rev]
          simp only [b, map_mul, map_inv]
          group
        _ = _ := by
          rw [mul_assoc, (P.commute_inclusion (P.component_offPlace (p g)) b).eq, inv_mul_cancel_left]
    have hc : h ∈ C := by
      change p h ∈ (standardInfiniteCompact K r).map (AdelicGL.ofInfinite K r).toMonoidHom
      rw [hp]
      let y := (archimedeanGLCoordinates K r).symm (P.mixedInclusion r b)
      have hy : AdelicGL.ofInfinite K r y = P.inclusion r b := rfl
      have hK := ((mem_standardCompact_iff K r (P.inclusion r b)).mp
        (P.inclusion_mem_standardCompact hb)).1
      rw [← hy, AdelicGL.infinite_ofInfinite] at hK
      exact ⟨y, hK, hy⟩
    refine ⟨Whittaker.rightTranslation ℂ E h f, Submodule.subset_span ⟨⟨h, hc⟩, rfl⟩, ?_⟩
    funext x
    change f ((k x * g) * h) = F ((a : R) + (x : R))
    rw [← AddCircle.coe_add, hF, add_comm, hk]
    congr 1
    dsimp only [h]
    group

end Langlands.KazhdanPatterson
