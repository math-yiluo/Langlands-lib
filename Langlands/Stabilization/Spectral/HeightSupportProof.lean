import Langlands.Stabilization.Spectral.HeightSupport
import Langlands.Stabilization.Spectral.InducedSliceProof
import Langlands.Representation.Archimedean.HarishChandraAdjointEnvelopingCenter
import Langlands.Global.AdelicIntertwiningNormalizedLevi

/-! # Support from the differential of the height lift -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Spectral

universe u w

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean Langlands.Geometry.Manifold

set_option backward.isDefEq.respectTransparency false

section Central

variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [Group N] [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
  [LieGroup 𝓘(ℝ,E) ∞ N] [LieGroup 𝓘(ℝ,E) (minSmoothness ℝ 3) N]
  (r : A → N) (hr : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ r) (h0 : r 0 = 1)

local notation "I" => 𝓘(ℝ,E)
local notation "𝔤" => GroupLieAlgebra I N
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤)

include hr h0 in
private theorem central_generator (hc : ∀ x, r x ∈ Subgroup.center N) (x : A) :
    UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (show 𝔤 from mfderiv 𝓘(ℝ,A) I r 0 x)) ∈
      Subalgebra.center ℂ 𝔘 := by
  apply mem_center_of_adjointEnveloping_fixed I
  intro g
  rw [adjointEnveloping_ι_tmul]
  have he : (fun y : N => g * y * g⁻¹) ∘ r = r := by
    funext y
    simp only [Function.comp_apply, Subgroup.mem_center_iff.mp (hc y) g, mul_inv_cancel_right]
  have hd := mfderiv_comp_of_eq (mdifferentiableAt_conjugation I g 1)
    (hr.mdifferentiableAt (by simp)) h0
  rw [he] at hd
  have ha : groupTangentConjugation I g (show 𝔤 from mfderiv 𝓘(ℝ,A) I r 0 x) =
      (show 𝔤 from mfderiv 𝓘(ℝ,A) I r 0 x) := by
    exact (congrArg (fun a : N => (mfderiv I I (fun y : N => g * y * g⁻¹) a
      (mfderiv 𝓘(ℝ,A) I r 0 x) : E)) h0.symm).trans (DFunLike.congr_fun hd x).symm
  rw [ha]

omit [FiniteDimensional ℝ E] [T2Space N] in
include hr h0 in
private theorem parts_empty {M : Type} [Group M] (inc : N →* M)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Representation ℂ M H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hact : ∀ x v, ρ (inc (r x)) v = v)
    (z : A → Subalgebra.center ℂ 𝔘)
    (hz : ∀ x, (z x).val = UniversalEnvelopingAlgebra.ι ℂ
      ((1 : ℂ) ⊗ₜ[ℝ] (show 𝔤 from mfderiv 𝓘(ℝ,A) I r 0 x)))
    (ν : Subalgebra.center ℂ 𝔘 →ₐ[ℂ] ℂ) (hn : ¬ (∀ x, ν (z x) = 0))
    (K GV : Subgroup M) (c : M → ℂ) : selectedParts I ρ hρ inc ν K GV c = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨W, hw, _⟩
  obtain ⟨v, hvW, hv, _, hvs⟩ := hw.2.1
  let π := archimedeanAction ρ hρ inc
  have he : orbitMap π v ∘ r = fun _ : A => v := funext fun x => hact x v
  have hd := mfderiv_comp_of_eq (hvs.mdifferentiableAt (x := 1) (by simp))
    (hr.mdifferentiableAt (by simp)) h0
  rw [he, mfderiv_const] at hd
  apply hn
  intro x
  have heig := hw.2.2.1 (z x) ⟨v, hvs⟩ hvW
  have hdv : lieDerivative I π (show 𝔤 from mfderiv 𝓘(ℝ,A) I r 0 x) v = 0 :=
    (congrArg (fun a : N => (mfderiv I 𝓘(ℝ,H) (orbitMap π v) a
      (mfderiv 𝓘(ℝ,A) I r 0 x) : H)) h0.symm).trans (DFunLike.congr_fun hd x).symm
  rw [hz, SmoothVectorManifold.envelopingAction_ι_tmul, one_smul] at heig
  exact (smul_eq_zero.mp (heig.symm.trans hdv)).resolve_right hv

end Central

private theorem zero_on_empty {M H : Type} [Group M] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : Representation ℂ M H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {S : Set (isotypicParts ρ hρ)} (hs : S = ∅)
    (T : selectedSpan S →L[ℂ] selectedSpan S) : T = 0 := by
  have he : selectedSpan S = ⊥ := by simp [selectedSpan, hs]
  ext1 x
  exact Subtype.ext ((Submodule.mem_bot ℂ).mp (le_of_eq he (T x).property))

set_option maxHeartbeats 4000000 in
/-- The generator of each lifted direction acts by zero on every selected
smooth vector. The logarithms recover the direction itself. -/
theorem heightSupport : HeightSupportStatement.{u,w} := by
  intro F _ _ G _ _ _ A _ _ _ _ _ D B κ R h _ _ s L V P
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G D.hsmooth
  let := smoothLieGroup F G D.hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F D.d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  let I := 𝓘(ℝ, smoothModel F D.d)
  let tangent : A → GroupLieAlgebra I (InfiniteAdelicGroupPoints F G) :=
    fun x => mfderiv 𝓘(ℝ,A) I B.infiniteLift 0 x
  have hr := B.contMDiff_infiniteLift D.hsmooth
  have h0 : B.infiniteLift 0 = 1 := by rw [Datum.infiniteLift, B.lift_zero, map_one]
  have he (x : A) : ofInfinite F G (B.infiniteLift x) = B.lift x := by
    rw [Datum.infiniteLift, ofInfinite_eq_pair, ← B.finite_lift x, pair_projections]
  have hd (x : A) (χ : rationalCharacters G) :
      infiniteCharacterLogDifferential F G D.hsmooth χ (tangent x) = B.embed x χ := by
    let e : A →ₗ[ℝ] ℝ :=
      { toFun := fun x => B.embed x χ
        map_add' := fun x y => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
    let g (a : InfiniteAdelicGroupPoints F G) := characterLog F G (ofInfinite F G a) χ
    have hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g := contMDiff_infiniteCharacterLog F G D.hsmooth χ
    have hm := mfderiv_comp_of_eq (hg.mdifferentiableAt (x := 1) (by simp))
      (hr.mdifferentiableAt (by simp)) h0
    have hcomp : g ∘ B.infiniteLift = ⇑e.toContinuousLinearMap := by
      funext x
      simp only [Function.comp_apply, g, he, B.log_lift]
      rfl
    rw [hcomp, ContinuousLinearMap.mfderiv_eq] at hm
    exact (congrArg (fun a => (mfderiv I 𝓘(ℝ,ℝ) g a (tangent x) : ℝ)) h0.symm).trans
      (DFunLike.congr_fun hm x).symm
  have hinj : Function.Injective tangent := by
    intro x y hxy
    have hxy' : B.embed x = B.embed y := by
      apply AddMonoidHom.ext
      intro χ
      rw [← hd, ← hd, hxy]
    rw [← B.project_embed x, ← B.project_embed y, hxy']
  have hc : ∀ x, B.infiniteLift x ∈ Subgroup.center (InfiniteAdelicGroupPoints F G) := by
    intro x
    apply Subgroup.mem_center_iff.mpr
    intro g
    have e := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G (B.lift_mem x))
      (ofInfinite F G g)
    simpa only [map_mul, infinite_ofInfinite, Datum.infiniteLift] using congrArg (infinite F G) e
  let z := fun x => (⟨_, central_generator B.infiniteLift hr h0 hc x⟩ :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra I (InfiniteAdelicGroupPoints F G))))
  have hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G := by
    obtain ⟨e, he'⟩ := R.geometric.1
    intro g hg
    rw [he']
    exact map_mem_canonicalSubgroup e hg
  have hv : ∀ j : Label F G D.hsmooth, ¬ (∀ x, j.ν (z x) = 0) →
      j.parts L V B.action B.norm_action = ∅ ∧ (∀ l, (selected j L V B P).selected l = ∅) ∧
      ∀ {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f Measure.haar) X,
        coefficient j L V B P hf X = 0 := by
    intro j hj
    have hm : j.parts L V B.action B.norm_action = ∅ := by
      apply parts_empty B.infiniteLift hr h0 (ofInfinite F G).toMonoidHom B.action B.norm_action
        _ z (fun _ => rfl) j.ν hj
      intro x
      change ∀ v, B.action (ofInfinite F G (B.infiniteLift x)) v = v
      rw [he]
      exact B.action_lift hθ x
    have hp (l) : (selected j L V B P).selected l = ∅ := by
      apply parts_empty B.infiniteLift hr h0 (ofInfinite F G).toMonoidHom (P.ρP l) (P.norm_ρP l)
        _ z (fun _ => rfl) j.ν hj
      intro x
      change ∀ v, P.ρP l (ofInfinite F G (B.infiniteLift x)) v = v
      rw [he]
      exact (inducedSlice (R.P l)).2 (R.source h l) _ (B.lift_mem x)
        (B.fixed _ (B.lift_mem x) (B.theta_lift hθ x))
    refine ⟨hm, hp, ?_⟩
    intro f hf X
    have ht (p : A) : Operators.trace j L V B P (piDisc j L V B P hf p) = 0 := by
      have hmain := zero_on_empty hm (piDisc j L V B P hf p).main
      have hprop (i : R.Pair) := zero_on_empty (hp i.1) ((piDisc j L V B P hf p).proper i)
      simp only [Operators.trace, hmain, hprop, operatorTrace_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
    simp [coefficient, ht]
  refine ⟨hinj, hd, z, fun _ => rfl, hv, ?_⟩
  intro f hf labels radius t
  let C := fun j : Label F G D.hsmooth => coefficient j L V B P hf 0
  let S := {j ∈ labels | radius j.ν = t}
  let S' := {j ∈ {j ∈ labels | ∀ x, j.ν (z x) = 0} | radius j.ν = t}
  change (∑' i : S, C i.val) = ∑' i : S', C i.val
  rw [tsum_subtype S C, tsum_subtype S' C]
  apply tsum_congr
  intro j
  by_cases hj : j ∈ S
  · rw [Set.indicator_of_mem hj]
    by_cases hz : ∀ x, j.ν (z x) = 0
    · exact (Set.indicator_of_mem (show j ∈ S' from ⟨⟨hj.1, hz⟩, hj.2⟩) C).symm
    · rw [Set.indicator_of_notMem (show j ∉ S' from fun e => hz e.1.2)]
      exact (hv j hz).2.2 hf 0
  · rw [Set.indicator_of_notMem hj,
      Set.indicator_of_notMem (show j ∉ S' from fun e => hj ⟨e.1.1, e.2⟩)]

end Langlands.Stabilization.Spectral
