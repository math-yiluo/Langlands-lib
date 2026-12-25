import Langlands.Stabilization.Local.WeightedCharacters.TraceTransfer
import Langlands.Stabilization.Local.WeightedCharacters.InnerStabilityProof
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

/-! # Proof of compact trace transfer on tempered lines -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Filter Classical Finset
open scoped _root_.Topology

universe u v w k r i a

variable {W : Type k} [Group W] [TopologicalSpace W] {H : LocalComparison.{u,v,w,k,r,i} W}
    {G : H.Geometry}

lemma LocalComparison.Matches.eq {l : H.Λ} {t : ↥(H.P.lower l)} (h : H.Matches l t) :
    H.R.ordinary.proj (H.C.mid l t) (H.C.thetaE H.f l t) =
    H.R.ordinary.proj (H.C.mid l t) ((H.C.levi l t).lift (H.x l)) := by
  apply h.1.eq_of_eval_eq
  intro j
  exact (h.2 j).trans ((H.C.levi l t).transfer.eval_apply j (H.x l)).symm

namespace TraceLine

variable (L : TraceLine H)

lemma ordinary_trace (y : ℝ) : L.ordinary y = L.τ y (H.transfer (H.x H.m)) := by
  rw [ordinary, show L.K y = _ from funext (L.tempered y)]
  have h := ((compactComparison H.D H.θ H.recθ).2.2.2.2 H.m ((L.τ y).comp H.transfer)).2.2.2.2
  rw [h ⊤]
  rfl

lemma stable_trace (y : ℝ) (s : ↥H.P.upper) :
    H.R.compact.subtract (H.R.maps.compactInvariant (L.K' y)) (H.C.top s)
      ((H.C.ambient s).lift H.f) = L.τ y (H.R.ordinary.proj H.base (H.C.input H.f H.m H.t s)) := by
  let p := H.R.ordinary.proj H.base
  have h : H.R.maps.compactInvariant (L.K' y) =
      fun g => (L.τ y).comp (p.comp (L.η H.base g)) := by
    rw [show L.K' y = _ from funext (L.tempered' y)]
    funext g
    exact ((compactComparison H.R.maps L.η L.recη).2.2.2.2 H.base ((L.τ y).comp p)).2.2.2.2 g
  rw [h, ← L.stable s]
  exact subtract_linear H.R.compact (fun g => p.comp (L.η H.base g)) (L.τ y) _ _

lemma endoscopic_trace (hm : H.Matches H.m H.t) (y : ℝ) :
    L.endoscopic y = L.τ y (H.transfer (H.x H.m)) := by
  have hu : univ.filter (H.P.proj H.m · = H.t) = univ :=
    filter_true_of_mem fun s _ => H.unique _
  let τ : (H.R.SB (H.C.mid H.m H.t)).Q →ₗ[ℂ] ℂ := L.τ y
  change L.endoscopic y = τ (H.R.ordinary.proj (H.C.mid H.m H.t)
    ((H.C.levi H.m H.t).lift (H.x H.m)))
  rw [← hm.eq, ComparisonMaps.thetaE, hu, H.datum, map_sum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [L.stable_trace, map_smul, map_smul, smul_eq_mul]
  rfl

lemma ordinary_mero : Meromorphic L.ordinary :=
  H.D.compactInvariant_meromorphic L.K L.mero ⊤ H.f

lemma endoscopic_mero : Meromorphic L.endoscopic := by
  intro z
  apply MeromorphicAt.fun_sum
  intro s _
  exact (MeromorphicAt.const ((H.P.G s).weight H.P.M) z).mul
    (subtract_meromorphic H.R.compact _ (H.R.maps.compactInvariant_meromorphic L.K' L.mero')
      (H.C.top s) ((H.C.ambient s).lift H.f) z)

lemma continuation (hm : H.Matches H.m H.t) (z : ℂ) :
    L.endoscopic =ᶠ[𝓝[≠] z] L.ordinary ∧ (L.Regular z → L.endoscopic z = L.ordinary z) := by
  have h := meromorphic_eq_of_real L.endoscopic_mero L.ordinary_mero
    (fun y => (L.endoscopic_trace hm y).trans (L.ordinary_trace y).symm) z
  exact ⟨h.1, fun hr => h.2 hr.2 hr.1⟩

end TraceLine

theorem traceTransfer : TraceTransferStatement.{u,v,w,k,r,i,a} := by
  intro W _ _
  constructor
  · intro H G hc hs
    have hm := hc hs H.m H.t
    refine ⟨fun l t => (hc hs l t).eq, fun L => ?_⟩
    exact ⟨fun y => ⟨L.endoscopic_trace hm y, L.ordinary_trace y⟩, L.endoscopic_mero,
      L.ordinary_mero, L.continuation hm⟩
  · intro Q hs
    have he : (fun y => (Q.L y).endoscopic (Q.z y)) = (fun y => (Q.L y).ordinary (Q.z y)) :=
      funext fun y => ((Q.L y).continuation (Q.comparison hs Q.H.m Q.H.t) (Q.z y)).2 (Q.regular y)
    exact congrArg (contourCoefficient Q.μ Q.e) he

end Langlands.Stabilization.Local.WeightedCharacters
