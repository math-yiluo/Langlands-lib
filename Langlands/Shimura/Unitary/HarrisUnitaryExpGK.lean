import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.Unitary.HarrisUnitaryChart
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientFactor
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Mathlib.Analysis.Calculus.MeanValue

/-! # The norm-one Harish-Chandra action from exponential derivatives -/

noncomputable section

open Filter NormedSpace Langlands.Archimedean
open scoped Asymptotics ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {d : I}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

local notation "G" => HarrisUnitaryGroup n I d
local notation "K" => harrisUnitaryCompact n I d
local notation "P" => harrisUnitaryStabilizerPair n I d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "S" => HarrisUnitaryLieModel n I d
local notation "mat" => harrisUnitaryMatrix (n := n) (I := I) (d := d)

variable (action : ↥(HarrisUnitaryGroup n I d) →* (H →L[ℂ] H))

local notation "α" => action.comp (harrisUnitaryCompact n I d).subtype
local notation "V" => (continuousFinite (X := H) α).toSubmodule
local notation "ρ" => (continuousFinite (X := H) α).toRepresentation

variable (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ
  (continuousFinite (action.comp (harrisUnitaryCompact n I d).subtype)).toSubmodule)

/-- The Lie action on the compact-finite vectors differentiates the bounded action
along the real one-parameter subgroups of the norm-one group. -/
def IsHarrisUnitaryExponentialDifferential : Prop :=
  ∀ (X : L) (hX : X ∈ harrisUnitaryRealForm n I d) (v : V),
    HasDerivAt (fun t => action (harrisUnitaryExpCurve X hX t) (v : H)) (ξ X v : H) (0 : ℝ)

variable (hξ : IsHarrisUnitaryExponentialDifferential action ξ)

private theorem harrisUnitaryExp_eq_expCurve (Y : S) (t : ℝ)
    {hY : HarrisUnitaryLieAlgebra.mk (Y : M) ∈ harrisUnitaryRealForm n I d} :
    harrisUnitaryExp n I d (t • Y) =
      harrisUnitaryExpCurve (HarrisUnitaryLieAlgebra.mk (Y : M)) hY t := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change exp (t • (Y : M)) i = exp (t • (Y : M) i)
  exact map_exp (Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) i)
    (continuous_apply i) (t • (Y : M))

include hξ in
private theorem exp_tangent_estimate (hπ : ∀ g x, ‖action g x‖ = ‖x‖) (v : V) :
    ∃ C : ℝ, ∀ Y : S, ‖action (harrisUnitaryExp n I d Y) (v : H) - (v : H)‖ ≤ C * ‖Y‖ := by
  let j : S →ₗ[ℝ] L :=
    { toFun := fun Y => HarrisUnitaryLieAlgebra.mk (Y : M)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ℓ : S →L[ℝ] H := LinearMap.toContinuousLinearMap
    ((((V).subtype.comp ((LinearMap.applyₗ v).comp ξ.toLinearMap)).restrictScalars ℝ).comp j)
  obtain ⟨C, -, hC⟩ := ContinuousLinearMap.bound ℓ
  refine ⟨C, fun Y => le_trans ?_ (hC Y)⟩
  have hY : j Y ∈ harrisUnitaryRealForm n I d := by
    change (Y : M) + harrisArchimedeanInvolution n I d (Y : M) = 0
    rw [mem_harrisUnitaryLieModel_iff.mp Y.2, add_neg_cancel]
  let e := harrisUnitaryExpCurve (j Y) hY
  have e0 : e 0 = 1 := (isHarrisUnitaryTangent_expCurve _ _).1
  have e1 : e 1 = harrisUnitaryExp n I d Y := by
    have ht := harrisUnitaryExp_eq_expCurve Y 1 (hY := hY)
    rw [one_smul] at ht
    exact ht.symm
  have hd (s : ℝ) : HasDerivAt (fun t => action (e t) (v : H)) (action (e s) (ℓ Y)) s := by
    have h := (hξ (j Y) hY v).scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
    have h' : HasDerivAt (fun t => action (e (t - s)) (v : H)) (ℓ Y) s := by
      rw [show ℓ Y = (ξ (j Y) v : H) from rfl]
      simpa only [Function.comp_def, id_eq, one_smul] using h
    have h'' : HasDerivAt (fun t => action (e s) (action (e (t - s)) (v : H)))
        (action (e s) (ℓ Y)) s :=
      ((action (e s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h'
    refine h''.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have ht : e s * e (t - s) = e t := by
      rw [← harrisUnitaryExpCurve_add, show s + (t - s) = t by abel]
    have eq := congrArg (fun g : G => action g (v : H)) ht
    rw [map_mul] at eq
    exact eq.symm
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := 1) (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => (hπ (e s) (ℓ Y)).le) (convex_Icc 0 1)
    (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  rw [e0, e1, map_one, one_apply_eq_self, sub_zero, norm_one, mul_one] at h
  exact h

set_option maxHeartbeats 600000 in
include hξ in
/-- Norm-preserving actions with the prescribed derivatives on real exponential curves
differentiate to the same action along arbitrary matrix tangent curves. -/
theorem hasDerivAt_harrisUnitary_of_exp (hπ : ∀ g x, ‖action g x‖ = ‖x‖)
    {γ : ℝ → G} {X : L} (hγ : IsHarrisUnitaryTangent γ X) (v : V) :
    HasDerivAt (fun t => action (γ t) (v : H)) (ξ X v : H) (0 : ℝ) := by
  have hX : X ∈ harrisUnitaryRealForm n I d := by
    change X.matrices + harrisArchimedeanInvolution n I d X.matrices = 0
    rw [mem_harrisUnitaryLieModel_iff.mp hγ.mem_lieModel, add_neg_cancel]
  let e := harrisUnitaryExpCurve X hX
  have he : IsHarrisUnitaryTangent e X := isHarrisUnitaryTangent_expCurve X hX
  let δ : ℝ → G := fun t => e (-t) * γ t
  have hδ₀ : δ 0 = 1 := by simp [δ, he.1, hγ.1]
  have hneg : HasDerivAt (fun t : ℝ => mat (e (-t))) (-X.matrices) 0 := by
    have hd := he.hasDerivAt_matrix.scomp_of_eq (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg (by simp)
    change HasDerivAt (fun t : ℝ => mat (e (-t))) ((-1 : ℝ) • X.matrices) 0 at hd
    rw [neg_one_smul] at hd
    exact hd
  have hδ : HasDerivAt (fun t => mat (δ t)) 0 0 := by
    have hp := hneg.mul hγ.hasDerivAt_matrix
    change HasDerivAt (fun t => mat (δ t))
      ((-X.matrices) * mat (γ 0) + mat (e (-(0 : ℝ))) * X.matrices) 0 at hp
    simpa [he.1, hγ.1, show mat (1 : G) = 1 from rfl] using hp
  let log := harrisUnitaryLogAt (1 : G)
  have hdom := (isOpen_harrisUnitaryChartDomain (1 : G)).mem_nhds
    (mem_harrisUnitaryChartDomain (1 : G))
  have hlog : DifferentiableAt ℝ log (mat (δ 0)) := by
    rw [hδ₀]
    exact ((contDiffOn_harrisUnitaryLogAt (1 : G)).contDiffAt hdom).differentiableAt (by simp)
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), harrisUnitaryExp n I d (log (mat (δ t))) = δ t := by
    have hp := hδ.continuousAt.eventually_mem (show harrisUnitaryChartDomain (1 : G) ∈
        𝓝 (mat (δ 0)) by rw [hδ₀]; exact hdom)
    filter_upwards [hp] with t ht
    simpa only [mul_one] using harrisUnitaryExp_logAt_mul (1 : G) (δ t) ht
  have hsmall : (fun t => log (mat (δ t))) =o[𝓝 0] (fun t : ℝ => t) := by
    obtain ⟨Df, hDf⟩ := hlog
    have hd := hDf.comp_hasDerivAt (0 : ℝ) hδ
    have hd₀ := hd.congr_deriv Df.map_zero
    simpa [Function.comp_def, log, hδ₀, harrisUnitaryLogAt_self] using hd₀.isLittleO
  obtain ⟨C, hC⟩ := exp_tangent_estimate action ξ hξ hπ v
  have hO : (fun t => action (γ t) (v : H) - action (e t) (v : H)) =O[𝓝 0]
      (fun t => log (mat (δ t))) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hb] with t ht
    have hm : e t * δ t = γ t := by
      change e t * (e (-t) * γ t) = γ t
      rw [← mul_assoc, ← harrisUnitaryExpCurve_add, add_neg_cancel]
      change e 0 * γ t = γ t
      rw [he.1, one_mul]
    have ha : action (γ t) (v : H) = action (e t) (action (δ t) (v : H)) := by
      rw [← hm, map_mul]
      rfl
    calc
      ‖action (γ t) (v : H) - action (e t) (v : H)‖ =
          ‖action (δ t) (v : H) - (v : H)‖ := by
        rw [ha, ← (action (e t)).map_sub]
        exact hπ _ _
      _ = ‖action (harrisUnitaryExp n I d (log (mat (δ t)))) (v : H) - (v : H)‖ :=
        congrArg (fun g : G => ‖action g (v : H) - (v : H)‖) ht.symm
      _ ≤ C * ‖log (mat (δ t))‖ := hC _
  have hz : HasDerivAt (fun t => action (γ t) (v : H) - action (e t) (v : H)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa [hγ.1, he.1] using hO.trans_isLittleO hsmall
  have hr := hz.add (hξ X hX v)
  change HasDerivAt (fun t => action (γ t) (v : H) - action (e t) (v : H) +
    action (e t) (v : H)) (0 + (ξ X v : H)) 0 at hr
  simpa only [sub_add_cancel, zero_add] using hr

set_option maxHeartbeats 1000000 in
include hξ in
private theorem harrisUnitary_exp_covariance (hn : 0 < n) (k : K) (X : L) (v : V) :
    action k.val (ξ X v : H) = (ξ ((P).ad k X) (ρ k v) : H) := by
  let eval (w : V) : L →ₗ[ℂ] H :=
    (V).subtype.comp ((LinearMap.applyₗ w).comp ξ.toLinearMap)
  let f := (action k.val).toLinearMap.comp (eval v)
  let f' := (eval (ρ k v)).comp ((P).ad k)
  have hff : f = f' := by
    apply LinearMap.ext_on (harrisUnitaryStabilizerPair_isCompatible hn).span_realForm
    intro Y hY
    change action k.val (ξ Y v : H) = (ξ ((P).ad k Y) (ρ k v) : H)
    have had : (P).ad k Y = harrisUnitaryAd n I d k.val Y := by
      change HarrisUnitaryGroup.adjoint n I d k.val Y = _
      rw [harrisUnitaryStabilizer_adjoint_eq]
    have hder := ((action k.val).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hξ Y hY v)
    have hAdY := harrisUnitaryAd_mem_realForm k.val hY
    have hder' := hξ (harrisUnitaryAd n I d k.val Y) hAdY (ρ k v)
    have heq : (fun t => action (harrisUnitaryExpCurve _ hAdY t) (ρ k v : H)) =
        fun t => action k.val (action (harrisUnitaryExpCurve Y hY t) (v : H)) := by
      funext t
      change action (harrisUnitaryExpCurve _ hAdY t) (action k.val (v : H)) = _
      rw [harrisUnitaryExpCurve_ad k.val hY t]
      have hm : (k.val * harrisUnitaryExpCurve Y hY t * k.val⁻¹) * k.val =
          k.val * harrisUnitaryExpCurve Y hY t := by simp
      calc
        _ = action ((k.val * harrisUnitaryExpCurve Y hY t * k.val⁻¹) * k.val) (v : H) := by
          rw [map_mul action (k.val * harrisUnitaryExpCurve Y hY t * k.val⁻¹) k.val]
          rfl
        _ = action (k.val * harrisUnitaryExpCurve Y hY t) (v : H) :=
          congrArg (fun g : G => action g (v : H)) hm
        _ = _ := by
          rw [map_mul]
          rfl
    rw [heq] at hder'
    rw [had]
    exact hder.unique hder'
  exact LinearMap.congr_fun hff X

include hξ in
/-- An actual continuous norm-preserving action whose compact-finite vectors carry
the exponential differential satisfies the norm-one `(𝔤, K)` axioms. -/
theorem harrisUnitary_isGKModule_of_exp (hn : 0 < n) (hcont : IsContinuousRepresentation action)
    (hπ : ∀ g x, ‖action g x‖ = ‖x‖) : (P).IsGKModule ρ ξ := by
  refine (P).isGKModule_continuousFinite (fun x => ?_) ξ
    (fun γ X hγ v => hasDerivAt_harrisUnitary_of_exp action ξ hξ hπ
      (show IsHarrisUnitaryTangent (fun t => (γ t).val) X from hγ) v)
    (harrisUnitary_exp_covariance action ξ hξ hn)
  exact hcont.comp (continuous_subtype_val.prodMk continuous_const)

end Langlands.Shimura
