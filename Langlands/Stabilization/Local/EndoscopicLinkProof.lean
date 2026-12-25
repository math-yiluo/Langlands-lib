import Langlands.Stabilization.Local.EndoscopicLink
import Langlands.Stabilization.Local.EndoscopicIntegralProof
import Langlands.Stabilization.Local.EndoscopicQuotientProof

/-! # Proof of the endoscopic link by regrouping and principal projection -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.LinkExpansion
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm CompactSystem Weighted

universe u v w r k x y z p q j

private theorem split_weight (P Q : Prop) (hQ : Q) (m n d : ℕ) (hn : n ≠ 0) :
    endoscopicFactor P m d = endoscopicFactor Q m n * endoscopicFactor P n d := by
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  by_cases hp : P
  · simp only [endoscopicFactor, ite_eq_left hp, ite_eq_left hQ, div_eq_mul_inv]
    rw [← mul_assoc, mul_assoc (m : ℂ) _ (n : ℂ), inv_mul_cancel₀ h, mul_one]
  · simp [endoscopicFactor, hp]

theorem regroup : RegroupStatement.{x,y,z,p,q} := by
  intro L _ T _ a V _ _ R θ ht
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_fiberwise univ (R.D.project l), lower, LeviProjection.lower]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : R.D.leviElliptic l b
  · rw [ht l b hb, map_sum, Finset.smul_sum]
    refine sum_congr rfl fun t h => ?_
    have e := (mem_filter.mp h).2
    subst b
    simp only [term, ite_eq_left hb, R.weight t, map_smul, smul_eq_mul]
    rw [split_weight _ _ hb _ _ _ (R.index_ne l _ hb), mul_assoc]
  · rw [endoscopicFactor, ite_eq_right hb, zero_smul]
    refine sum_eq_zero fun t h => ?_
    simp only [term, (mem_filter.mp h).2, ite_eq_right hb, mul_zero]

theorem Principal.link {L : Type x} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {V : L → Type z} [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)]
    {c : ℂ} {P : ∀ l, Module.Dual ℂ (V l)} {θE : ∀ l, V l}
    (D : Principal.{u,v,x,z,q} c P θE) (ordinary : LinkStatement.{u,v,x,z}) :
    c = ∑ l, P l (θE l) := by
  have h := ordinary D.C D.J D.cI D.compact D.φ D.off D.θ D.theta P D.invariant ⊤ D.f
  rw [D.identity, h, filter_true_of_mem (fun l _ => le_top)]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l = ⊥
  · subst l
    obtain ⟨Y, _, _, π, d, hp, he⟩ := D.stable
    rw [hp, LinearMap.comp_apply, LinearMap.comp_apply, he]
  · rw [D.above l hl]

theorem Transferred.link {L : Type x} [Fintype L] {V : L → Type z}
    [∀ l, AddCommGroup (V l)] [∀ l, Module ℂ (V l)] {B D : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    {I : Dist D →ₗ[ℂ] Dist B} {δ : Dist D} {f : B.Q}
    {P : ∀ l, Module.Dual ℂ (V l)} {θE : ∀ l, V l}
    (h : Transferred.{u,v,w,r,k,x,y,z,p,q} (W := W) I δ f P θE) :
    I δ f = ∑ l, P l (θE l) := by
  obtain ⟨ι, A, H, S, cI, F, R, rfl, hθ, hP, hs⟩ := h
  rw [F.compactIntegral_apply]
  simp_rw [hs, hP]
  exact regroup R θE hθ

theorem transferLink (ordinary : LinkStatement.{u,v,x,z}) :
    TransferLinkStatement.{u,v,w,r,k,x,y,z,p,q,j} := by
  intro L _ _ _ _ V _ _ A B W _ _ ι _ E U I G hc f P θE h
  let ψ : Module.Dual ℂ (Dist A) := ∑ l, (P l).flip (θE l)
  have eval (γ : Dist A) : ψ γ = ∑ l, P l γ (θE l) := by
    simp only [ψ, LinearMap.sum_apply, LinearMap.flip_apply]
  intro γ hγ
  rw [← eval]
  refine (singleTransfer E U I G hc f ψ).mpr ?_ γ hγ
  intro i δ hδ
  rw [eval]
  rcases h i δ hδ with hD | h'
  · obtain ⟨D⟩ := hD
    exact D.link ordinary
  · exact h'.link

theorem endoscopicLink : EndoscopicLinkStatement.{u,v,w,r,k,x,y,z,p,q,j} :=
  ⟨regroup, transferLink⟩

end Langlands.Stabilization.Local.LinkExpansion
