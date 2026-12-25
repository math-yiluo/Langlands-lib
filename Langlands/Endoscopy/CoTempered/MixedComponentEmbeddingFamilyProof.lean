import Langlands.Endoscopy.CoTempered.MixedComponentEmbeddingFamily
import Langlands.Endoscopy.CoTempered.JacquetProjectionProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof

/-! # Maximality and the two mixed embeddings -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification MixedEndpoint ECR.NegativePacking
open scoped Classical
universe u g r i o w t v k a l h

set_option maxHeartbeats 900000 in
theorem mixedComponentEmbeddingFamily : MixedComponentEmbeddingFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h} := by
  intro V grp top K B J Λ S R W inst ok c C dual hρ hg x y z d I A outside
  refine ⟨?_,?_,?_⟩
  · intro e he hpar
    have hd := C.hd
    have big : C.d + 2 ≤ e := by omega
    have pos : I.T.jac C.ρ e (atom (TableOcc.code I.swap.occ)) = 0 := by
      by_cases ht : e ≤ C.t
      · have hm := C.mem e he.le ht hpar
        have hl := C.mem (e-2) (by omega) (by omega) (by omega)
        have h : (C.ρ,e) ∈ TableOcc.param I.T.L I.swap.occ := I.swap.param.symm ▸ hm
        obtain ⟨T⟩ := I.T.top _ _ _ (by omega) h
        have hz : I.T.spectrum.system.deriv C.ρ e I.swap.occ = none := by
          apply (T.vanishing_iff h).mpr
          have hl' : (C.ρ,e-2) ∈ TableOcc.param I.T.L I.swap.occ := I.swap.param.symm ▸ hl
          refine .inl ⟨by omega,hl',fun eq => ?_⟩
          have hc : correction c.X.φ₀ C.ρ (e-2) = correction c.X.φ₀ C.ρ e := by
            simp only [correction, show Even (e-2) ↔ Even e by simp only [Nat.even_iff]; omega]
          change TableOcc.gen I.T.L I.swap.occ C.ρ e = TableOcc.gen I.T.L I.swap.occ C.ρ (e-2) at eq
          have hs := C.signs e he ht hpar
          rw [I.swap.values c.lengthParity _ _ hm,I.swap.values c.lengthParity _ _ hl,hc,← eq,
            CharZero.eq_neg_self_iff] at hs
          have ne : correction c.X.φ₀ C.ρ e ≠ 0 := by unfold correction; split <;> simp
          have hz := (mul_eq_zero.mp hs).resolve_left ne
          have hsquare := TableOcc.gen_sq I.T.L I.swap.occ C.ρ e
          simp [hz] at hsquare
        have hp := T.none_iff.mp hz
        have hone : (TableOcc.param I.T.L I.swap.occ).count (C.ρ,e) = 1 := by
          rw [I.swap.param,C.single e he ht hpar]
        change (I.T.jac C.ρ e ^ (TableOcc.param I.T.L I.swap.occ).count (C.ρ,e))
          (atom (TableOcc.code I.swap.occ)) = 0 at hp
        rwa [hone,pow_one] at hp
      · exact outside e (by omega) (by rw [I.swap.param]; exact C.absent e (by omega) hpar)
    refine ⟨pos,?_⟩
    have hsource : I.run.U.symm (TableOcc.code I.swap.occ) = c.inducingClass := by
      unfold StarPacketCase.inducingClass
      rw [← c.mark.inducing]
      exact JacquetHead.preimage I.source I.swap.assigned c.T.inducingOcc
    have h := (I.run.commute e (by omega)).symm.power_zero_iff 1 (TableOcc.code I.swap.occ)
    rw [pow_one,pow_one,hsource] at h
    exact h.mp pos
  · rintro D ⟨H⟩
    let := LocalGroup.isNonarchimedean (B.group I.swap.occ.key)
    exact jacquetProjection _ _ _ _ H _ (Nat.factorial_pos _) A.positive
  · rintro D ⟨H⟩
    let := LocalGroup.isNonarchimedean c.X.D.inducing.group
    exact jacquetProjection _ _ _ _ H _ (Nat.factorial_pos _) A.negative

end Langlands.Endoscopy.CoTempered
