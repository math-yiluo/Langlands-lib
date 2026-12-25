import Langlands.Stabilization.Local.StableTransport
import Langlands.Stabilization.Local.StableThetaProof

/-! # Transport of stable subtraction and descent of central projections -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r t k l m n p q

private theorem compare_lift {ι : Type w} {C D : ι → Tests.{l,m}}
    {W : Type k} [Group W] [TopologicalSpace W] (T : StableSystem.{l,m,w,n,k} C D W)
    {U : Type p} [AddCommGroup U] [Module ℂ U] (base : Row C U)
    {G H : ι} (h : G = H) (x : (C G).Q) (y : (D H).Q)
    (hp : T.proj H (h ▸ x) = y) (hd : T.Descends base H) :
    T.subtract base G x = T.stable base H y := by
  subst H
  rw [← hp]
  exact ((T.descends_iff base G).mp hd x).symm

theorem transport : TransportStatement.{u,v,w,r,t,k,l,m,n,p} := by
  intro ι A B C D W _ _ S T V _ _ U _ _ base base' p q h hd hb G
  induction G using (measure S.dim).wf.induction with
  | h G ih =>
    intro x
    obtain ⟨e, he⟩ := h G
    rw [S.subtract_apply, T.subtract_apply, map_sub, hb, map_sum, ← Equiv.sum_comp e]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨hc, hG, ht⟩ := he s
    rw [map_smul, hc]
    congr 1
    let y := S.lift (S.child G s) (S.transfer G s x)
    change p (S.subtract base (S.child G s) y) = _
    rw [ih (S.child G s) (S.smaller G s)]
    exact compare_lift T base' hG _ _ (ht x y (S.proj_lift _ _)) (hd G (e s))

private theorem descend {X : Type u} [AddCommGroup X] [Module ℂ X]
    {Y : Type q} [AddCommGroup Y] [Module ℂ Y] {U : Type p} [AddCommGroup U] [Module ℂ U]
    (P : X →ₗ[ℂ] Y) (F : X →ₗ[ℂ] U) (hp : Function.Surjective P)
    (hk : LinearMap.ker P ≤ LinearMap.ker F) : ∃! f : Y →ₗ[ℂ] U, ∀ x, f (P x) = F x := by
  obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have he : ∀ x, F (s (P x)) = F x := by
    intro x
    have e : P (s (P x)) = P x := LinearMap.congr_fun hs (P x)
    have hx : s (P x) - x ∈ LinearMap.ker P := by rw [LinearMap.mem_ker, map_sub, e, sub_self]
    exact sub_eq_zero.mp ((map_sub F _ _).symm.trans (LinearMap.mem_ker.mp (hk hx)))
  refine ⟨F.comp s, he, fun g hg => ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hp y
  exact (hg x).trans (he x).symm

theorem centralProjection : CentralProjectionStatement.{u,v,w,r,t,k,n,p,q} := by
  intro ι A B W _ _ S V _ _ base Z _ χ τ ρ ht hd hb G Y _ _ U _ _ P Q hp hQ
  refine descend P (Q.comp (S.subtract base G)) hp.1 (hp.2.trans (iSup_le fun z => ?_))
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_smul, map_sub, map_smul,
    ← transport S S base base (ρ z) (τ z) (ht z) hd (hb z) G x, hQ, sub_self]

theorem comparison : ComparisonStatement.{u,v,w,r,t,k,l,m,p,q} := by
  intro ι A B W _ _ S V _ _ base a b ht hd hb G Y _ _ Y' _ _ U _ _ U' _ _ P P' Q Q'
    F F' q p hp hP hQ hF hF' y
  obtain ⟨x, rfl⟩ := hp y
  rw [hF, ← hP, hF', ← hQ, transport S S base base b a ht hd hb]

theorem stableTransport : StableTransportStatement.{u,v,w,r,t,k,l,m,n,p,q} :=
  ⟨transport, centralProjection, comparison⟩

end Langlands.Stabilization.Local.StableSystem
