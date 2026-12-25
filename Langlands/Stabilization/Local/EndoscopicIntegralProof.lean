import Langlands.Stabilization.Local.EndoscopicIntegral
import Langlands.Stabilization.Local.EndoscopicThetaProof

/-! # Evaluation and compact support at one elliptic Levi datum -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EndoscopicFamily
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm CompactSystem

universe u v w r k l m s z
variable {ι : Type w} {A B : ι → Tests.{u,v}} {C D : Tests.{u,v}}
  {W : Type k} [Group W] [TopologicalSpace W]
  (F : EndoscopicFamily.{u,v,w,k,l} C B W) (S : StableSystem.{u,v,w,r,k} A B W)
  (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G))

theorem subtract_eval (δ : Dist D) (G : ι) (x : (A G).Q) :
    S.subtract (fun H => (cI H).flip) G x δ = S.subtract (fun H => cI H δ) G x := by
  induction G using (measure S.dim).wf.induction with
  | h G ih =>
    rw [S.subtract_apply, S.subtract_apply]
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, StableSystem.stable, LinearMap.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun s _ => congrArg (S.coeff G s • ·)
      (ih (S.child G s) (S.smaller G s) _)

theorem stable_eval (δ : Dist D) (G : ι) (x : (B G).Q) :
    S.stable (fun H => (cI H).flip) G x δ = S.stable (fun H => cI H δ) G x :=
  subtract_eval S cI δ G (S.lift G x)

theorem compactIntegral_apply (δ : Dist D) (x : C.Q) :
    F.compactIntegral S cI δ x = ∑ s, F.coeff s *
      S.stable (fun G => cI G δ) (F.groupAt s) (F.transfer s x) := by
  simp only [compactIntegral, LinearMap.flip_apply, theta_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, stable_eval, smul_eq_mul]

theorem principalIntegral_eq (G : ι) : principalIntegral S cI G = cI G := by
  rw [principalIntegral, principal_eq]
  rfl

theorem compactIntegralStatement : CompactIntegralStatement.{u,v,w,r,k,l} := by
  intro ι A B C D W _ _ S cI
  refine ⟨fun F => F.compactIntegral_apply S cI, ?_⟩
  intro G δ x
  simp only [principalIntegral_eq, StableSystem.stableIntegral, S.subtract_apply, smul_eq_mul,
    sub_add_cancel, and_self]

theorem compactIntegralSupport (stable : StableSystem.StableSupportStatement.{u,v,w,r,k,m,s,z}) :
    CompactIntegralSupportStatement.{u,v,w,r,k,l,m,s,z} := by
  intro ι A B C D W _ _ S cI M X _ _ _ Γ supp δ hc
  refine ⟨?_, fun G => by rw [principalIntegral_eq]; exact hc G⟩
  intro F x
  have hs := stable S M supp (fun γ G => cI G (δ γ)) hc
  choose Ω hΩ hv using fun s => (hs (F.groupAt s)).2 (F.transfer s x)
  refine ⟨⋃ s, Ω s, isCompact_iUnion hΩ, fun γ hγ => ?_⟩
  simp only [compactIntegral_apply]
  apply Finset.sum_eq_zero
  intro s _
  refine mul_eq_zero.mpr (Or.inr ?_)
  apply hv s γ
  apply hγ.mono_right
  rintro y ⟨m,z,hz,he⟩
  exact ⟨m,z,Set.mem_iUnion.mpr ⟨s,hz⟩,he⟩

theorem endoscopicIntegral : EndoscopicIntegralStatement.{u,v,w,r,k,l,m,s,z} :=
  ⟨compactIntegralStatement,compactIntegralSupport⟩

end Langlands.Stabilization.Local.EndoscopicFamily
