import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketValues
import Langlands.Endoscopy.GlobalPacket.Exhaustion.BoundedRankTrace
import Langlands.Analysis.TraceClassIdealProof

/-! # Extending factored traces along a fixed finite test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace Classical
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe v p r g d w a

private theorem agree {A : Type a} [SeminormedAddCommGroup A] [NormedSpace ℂ A]
    {W : Set A} {b : A} (hb : b ∈ closure (Submodule.span ℂ W : Set A))
    (f g : A →L[ℂ] ℂ) (h : ∀ x ∈ W, f x = g x) : f b = g b := by
  refine closure_minimal (s := (Submodule.span ℂ W : Set A)) (t := {x | f x = g x}) ?_
    (isClosed_eq f.continuous g.continuous) hb
  intro x hx
  change x ∈ Submodule.span ℂ W at hx
  change f x = g x
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ hi hj => rw [map_add, map_add, hi, hj]
  | smul c _ _ hi => rw [map_smul, map_smul, hi]

theorem packetValues : PacketValuesStatement.{v,p,r,g,d,w,a} := by
  intro pure prod F _ _ X _ _ σ O A _ _ S test z trace W h b hb L ht hz T
  obtain ⟨U, S₀, N, h⟩ := h
  constructor
  · intro i hi
    obtain ⟨P, R, ρ, B, hB, hπ, hU, ⟨D, hD, K, hK, hk⟩, hw⟩ := h i
    let tuple := fun v => i.val.occ (.inl v)
    let c := ∏ v ∈ S, z v (i.val.occ (.inr v))
    let e : A →L[ℂ] ℂ := (ContinuousLinearMap.proj tuple).comp trace
    have he (x) : (c • e) x = trace x tuple * c := mul_comm _ _
    have hv : traceOnImage D K hk b = (c • e) b := by
      refine agree hb _ _ fun x hx => ?_
      obtain ⟨u, M, hf, hm, hr, hp, -, hi', hz'⟩ := hw x hx
      have hfac := pure N P R ρ hπ hU T (test x).val u hf _ M (B.integral _) hm
      have htr := ((prod R _ M hfac).2 T hr (fun v h => hp v h (hi v h))).2
      rw [traceOnImage_apply, hD, htr, he, show trace x tuple = _ from hi']
      rw [Finset.prod_disjSum]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun v h => (hz' v h).symm)
    rw [traceOnImage_apply, hD, he, ht] at hv
    refine (congrArg (fun τ : TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ) =>
      operatorTrace (τ.act (test b))) hB).trans ?_
    change operatorTrace (B.act (test b)) = _
    rw [hv, Finset.prod_disjSum]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun v h =>
      congrFun (hz v h) (i.val.occ (.inr v)))
  · rintro i ⟨v, hv, hi⟩
    obtain ⟨P, R, ρ, B, hB, hπ, hU, ⟨D, hD, K, hK, hk⟩, hw⟩ := h i
    have he : traceOnImage D K hk b = (0 : A →L[ℂ] ℂ) b := by
      refine agree hb _ _ fun x hx => ?_
      obtain ⟨u, M, hf, hm, -, -, hzero, -, -⟩ := hw x hx
      have hfac := pure N P R ρ hπ hU T (test x).val u hf _ M (B.integral _) hm
      rw [traceOnImage_apply, hD, (prod R _ M hfac).1 ⟨v, hzero v hv hi⟩,
        operatorTrace_zero, zero_apply]
    refine (congrArg (fun τ : TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ) =>
      operatorTrace (τ.act (test b))) hB).trans ?_
    rw [traceOnImage_apply, hD, zero_apply] at he
    exact he

end Langlands.Endoscopy.GlobalPacket.Exhaustion
