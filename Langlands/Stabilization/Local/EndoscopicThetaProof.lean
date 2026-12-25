import Langlands.Stabilization.Local.EndoscopicTheta
import Langlands.Stabilization.Local.StableThetaProof
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Height multiplication and symmetries of the first endoscopic sum -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EndoscopicFamily
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r t k l p

variable {ι : Type w} {A B : ι → Tests.{u,v}} {C D : Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (F : EndoscopicFamily.{u,v,w,k,l} C B W) (S : StableSystem.{u,v,w,r,k} A B W)
    {V : Type t} [AddCommGroup V] [Module ℂ V] (base : Row A V)

theorem theta_apply (x : C.Q) : F.theta S base x =
    ∑ s, F.coeff s • S.stable base (F.groupAt s) (F.transfer s x) := by
  simp only [theta, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

theorem multiplier_transfer {m : Matching C D} (hm : m.Determines) {T : C.Q →ₗ[ℂ] D.Q}
    (hT : m.IsTransfer T) {b : C.Index → ℂ} {c : D.Index → ℂ}
    {d : Module.End ℂ C.Q} {q : Module.End ℂ D.Q} (hd : Multiplier C b d)
    (hq : Multiplier D c q) (h : ∀ j : m.regular, ∀ i ∈ (m.coeff j).support, b i = c j.val)
    (x : C.Q) : T (d x) = q (T x) := by
  apply hm.eq_of_eval_eq
  intro j
  rw [hq, hT.eval_apply, hT.eval_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hd, h j i hi, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

variable {S base}

theorem Covers.stable {G H : ι} {q : (B G).Q →ₗ[ℂ] (B H).Q} {p : Module.End ℂ V}
    (h : Covers S base G H q p) (hd : S.Descends base H) (x : (B G).Q) :
    S.stable base H (q x) = p (S.stable base G x) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨h₁, h₂⟩ := ha (S.lift G x)
  rw [S.proj_lift] at h₁
  rw [← h₁, (S.descends_iff base H).mp hd, h₂]
  rfl

theorem family : FamilyStatement.{u,v,w,r,t,k,l} := by
  intro ι A B C W _ _ F S V _ _ base hd
  refine ⟨?_, ?_, ?_⟩
  · intro x y hy
    rw [theta_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hy s, (S.descends_iff base _).mp (hd s)]
  · intro b c d q p hb hc hrow hcov x
    rw [theta_apply, theta_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [multiplier_transfer (F.determines s) (F.isTransfer s) hb (hc s) (hrow s),
      (hcov s).stable (hd s), map_smul]
  · intro aut ha x a h
    obtain ⟨e, he⟩ := ha a h
    rw [theta_apply, map_sum]
    refine Fintype.sum_equiv e _ _ fun s => ?_
    obtain ⟨hc, q, hq, hcov⟩ := he s
    have hq' : F.transfer (e s) x = q.toLinearMap (F.transfer s x) := by
      apply (F.determines (e s)).eq_of_eval_eq
      intro j
      exact ((F.isTransfer _).eval_apply j x).trans (hq.eval_apply j x).symm
    rw [map_smul, hc, hq', hcov.stable (hd (e s))]
    rfl

theorem principal_eq (S : StableSystem.{u,v,w,r,k} A B W) (base : Row A V) (G : ι) :
    principal S base G = base G := by
  refine LinearMap.ext fun x => ?_
  simp only [principal, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, S.subtract_apply, sub_add_cancel]

theorem principalStatement : PrincipalStatement.{u,v,w,r,t,k,p} := by
  intro ι A B W _ _ S V _ _ U _ _ pst θ G
  dsimp only
  rw [principal_eq]
  refine ⟨rfl, ?_, ?_⟩
  · intro d q p hθ hp x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hθ, hp]
  · exact fun aut ha x a h => ha a h (θ G x)

theorem endoscopicTheta : EndoscopicThetaStatement.{u,v,w,r,t,k,l,p} :=
  ⟨family, principalStatement⟩

end Langlands.Stabilization.Local.EndoscopicFamily
