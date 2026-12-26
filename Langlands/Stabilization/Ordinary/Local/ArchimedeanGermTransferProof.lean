import Langlands.Stabilization.Ordinary.Local.ArchimedeanGermTransfer
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Local duality and differentiation of the matching equations -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped ContDiff

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Ordinary.Local

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equality on a dense regular part of a neighborhood suffices, even when
zero and entire hyperplanes have been excluded. -/
private theorem smooth_eq_near {U : Set E} (hU : closure U ∈ 𝓝 (0 : E))
    {a b : E → ℂ} (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0)
    (h : a =ᶠ[𝓝[U] 0] b) : a =ᶠ[𝓝 0] b := by
  have hac : ContDiffAt ℝ 0 a 0 := ha.of_le bot_le
  have hbc : ContDiffAt ℝ 0 b 0 := hb.of_le bot_le
  have he : ∀ᶠ x in 𝓝 (0 : E), x ∈ U → a x = b x := eventually_nhdsWithin_iff.mp h
  filter_upwards [hU, hac.eventually (by simp), hbc.eventually (by simp), he.eventually_nhds]
    with x hx ha' hb' he'
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h' : a =ᶠ[𝓝[U] x] b := eventually_nhdsWithin_iff.mpr he'
  exact tendsto_nhds_unique (ha'.continuousAt.continuousWithinAt.congr' h')
    hb'.continuousAt.continuousWithinAt

/-- The radial derivative acts complex linearly on tests even though the
parameter space and the differentiation are real. -/
def radialDistribution {B : Tests.{u,v}} (b : E → Dist B)
    (hb : ∀ g, ContDiffAt ℝ ∞ (fun x => b x g) 0) (n : ℕ) (d : Fin n → E) : Dist B where
  toFun g := iteratedFDeriv ℝ n (fun x => b x g) 0 d
  map_add' g h := by
    simp only [map_add]
    have he := iteratedFDeriv_add_apply (i := n) ((hb g).of_le (by simp))
      ((hb h).of_le (by simp))
    exact congrArg (fun t => t d) he
  map_smul' c g := by
    simp only [map_smul]
    have he := iteratedFDeriv_const_smul_apply (a := c) (i := n) ((hb g).of_le (by simp))
    exact congrArg (fun t => t d) he

theorem archimedeanGermTransfer : ArchimedeanGermTransferStatement.{u,v,w} := by
  intro A B m T hT L L' hnear hdet
  have hlocal : (geometricAt B L').map T.dualMap ≤ geometricAt A L := by
    rintro _ ⟨δ, hδ, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualAnnihilator δ).mp hδ _ (hnear.transfer_vanishing hT hdet hf)
  refine ⟨hlocal, ?_, ?_⟩
  · intro f g
    constructor
    · intro he δ hδ
      have hz : T f - g ∈ vanishing B L' := by
        apply hdet
        filter_upwards [he] with k hk hreg
        rw [map_sub, hk hreg, sub_self]
      have h := (Submodule.mem_dualAnnihilator δ).mp hδ _ hz
      rw [map_sub, sub_eq_zero] at h
      exact h
    · intro he
      have hz : T f - g ∈ vanishing B L' := by
        apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
        intro δ hδ
        rw [map_sub, sub_eq_zero]
        exact he δ hδ
      change ∀ᶠ k in L', B.eval k (T f - g) = 0 at hz
      filter_upwards [hz] with k hk _
      rwa [map_sub, sub_eq_zero] at hk
  intro E _ _ U hU a b ha hb hpair n d
  let δ := radialDistribution b hb n d
  have hδ : δ ∈ geometricAt B L' := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro g hg
    let V := {k | B.eval k g = 0}
    let ev := (Module.Dual.eval ℂ B.Q g).comp (LinearMap.snd ℂ (Dist A) (Dist B))
    have hker : orbitalPairs m V ≤ LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      exact LinearMap.mem_ker.mpr hk
    have hzero : (fun x => b x g) =ᶠ[𝓝[U] 0] (0 : E → ℂ) := by
      filter_upwards [hpair V hg] with x hx
      exact LinearMap.mem_ker.mp (hker hx)
    have he := smooth_eq_near (b := (0 : E → ℂ)) hU (hb g) contDiffAt_const hzero
    change iteratedFDeriv ℝ n (fun x => b x g) 0 d = 0
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero]
    rfl
  refine ⟨δ, hδ, hlocal ⟨δ, hδ, rfl⟩, ?_, fun _ => rfl⟩
  intro f
  let K := LinearMap.fst ℂ (Dist A) (Dist B) - T.dualMap.comp (LinearMap.snd ℂ (Dist A) (Dist B))
  have hker : orbitalPairs m Set.univ ≤ LinearMap.ker K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, _, rfl⟩
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (dualMap_eval hT k).symm
  have hreg : (fun x => b x (T f)) =ᶠ[𝓝[U] 0] (fun x => a x f) := by
    filter_upwards [hpair _ univ_mem] with x hx
    have he : a x - T.dualMap (b x) = 0 := LinearMap.mem_ker.mp (hker hx)
    exact LinearMap.congr_fun (sub_eq_zero.mp he).symm f
  have he := smooth_eq_near hU (hb (T f)) (ha f) hreg
  exact congrArg (fun t => t d) (he.iteratedFDeriv ℝ n).eq_of_nhds

end Langlands.Stabilization.Ordinary.Local
