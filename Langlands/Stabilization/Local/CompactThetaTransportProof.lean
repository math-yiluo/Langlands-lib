import Langlands.Stabilization.Local.CompactThetaTransport
import Langlands.Stabilization.Local.CompactThetaProof

/-! # Transport by uniqueness of the compact theta expansion -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.CompactSystem
open Endoscopy.SimultaneousTransfer

universe u v w t r s

private theorem transport : TransportStatement.{u,v,w,t,r,s} := by
  intro ι _ _ A κ _ _ B C D V _ _ W _ _ φ ψ θ η hθ hη p q hq
  let Φ := fun G => p.comp (φ G)
  let Θ : Row A W := fun G => p.comp (θ G)
  obtain ⟨iffC, uniqC, _⟩ := compactThetaStatement.{u,v,w,s,u} C Φ
  have hΘ : C.Recursion Φ Θ := by
    intro G f
    simp only [Θ, Φ, LinearMap.comp_apply, hθ G f, map_sub, map_sum]
  have he := ((compactThetaStatement.{u,v,r,s,u} D ψ).1 η).mp hη
  unfold Expansion at he
  have hsum (G : ι) (f : (A G).Test) :
      Φ G f = ∑ K, η K (∑ H, D.cφ K H (q G H f)) := by
    simp only [Φ, LinearMap.comp_apply, hq G f, he, map_sum]
    rw [sum_comm]
  constructor
  · intro t ht
    unfold MatrixChange at ht
    let R : Row A W := fun L => ∑ K, (η K).comp (t L K)
    have hR : C.Expansion Φ R := by
      intro G f
      simp only [hsum, ← ht, map_sum, R, LinearMap.sum_apply, LinearMap.comp_apply]
      rw [sum_comm]
    have hr := uniqC Θ R hΘ ((iffC R).mpr hR)
    intro G x
    change Θ G x = _
    rw [hr]
    simp only [R, LinearMap.sum_apply, LinearMap.comp_apply]
  · intro e t ht
    unfold ReindexedChange at ht
    let R : Row A W := fun L => (η (e L)).comp (t L)
    have hR : C.Expansion Φ R := by
      intro G f
      simp only [hsum, R, LinearMap.comp_apply, ht]
      exact (e.sum_comp (fun K => η K (∑ H, D.cφ K H (q G H f)))).symm
    have hr := uniqC Θ R hΘ ((iffC R).mpr hR)
    intro G x
    exact DFunLike.congr_fun (congrFun hr G) x

private theorem move_index {ι : Type w} {A : ι → Tests.{u,v}}
    {V : Type t} [AddCommGroup V] [Module ℂ V] (η : Row A V)
    {L G : ι} (h : L = G) (x : (A L).Q) : η L x = η G (h ▸ x) := by
  subst L
  rfl

private theorem symmetry : SymmetryStatement.{u,v,w,t} := by
  intro ι _ _ A C D V _ _ φ ψ θ η hθ hη
  have T := transport.{u,v,w,t,w,t} C D φ ψ θ η hθ hη
  refine ⟨?_, ?_, ?_⟩
  · intro q hq ht
    funext G
    exact LinearMap.ext ((T _ q hq).2 _ _ ht G)
  · intro p q e t hq ht G h a ha hs
    have hh (x) : a⁻¹ • p (θ G x) = η G x := by
      rw [(T p q hq).2 e t ht G x, move_index η h (t G x), hs, map_smul, inv_smul_smul₀ ha]
    refine ⟨hh, fun hp => LinearMap.ext fun x => ?_⟩
    simpa only [hp, LinearMap.smul_apply, LinearMap.id_apply, inv_smul_smul₀ ha] using hh x
  · intro p d t hp ht
    let q : ∀ G H, (A G).Test →ₗ[ℂ] (A H).Test := fun G =>
      Function.update (fun H => (0 : (A G).Test →ₗ[ℂ] (A H).Test)) G (d G)
    have hq : OrdinaryChange φ φ p q := by
      intro G f
      rw [hp, sum_eq_single G]
      · simp [q]
      · intro H _ h
        simp [q, Function.update_of_ne h]
      · simp
    have hc : C.ReindexedChange C (Equiv.refl _) t q := by
      intro G L f
      change t L (C.cφ L G f) = ∑ H, C.cφ L H (q G H f)
      rw [ht, sum_eq_single G]
      · simp [q]
      · intro H _ h
        simp [q, Function.update_of_ne h]
      · simp
    exact (transport.{u,v,w,t,w,t} C C φ φ θ θ hθ hθ p q hq).2 (Equiv.refl ι) t hc

theorem compactThetaTransport : CompactThetaTransportStatement.{u,v,w,t,r,s} :=
  ⟨transport, symmetry⟩

end Langlands.Stabilization.Local.CompactSystem
