import Langlands.Endoscopy.GlobalPacket.Exhaustion.ResidualSupport
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticSupportProof

/-! # Reading the paired part of a selected inducing sum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 3200000
open scoped CategoryTheory.MonObj Classical
open Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u

theorem residualSupport : ResidualSupportStatement.{u} := by
  intro F _ _ E _ _ _ _ n c T C S G A _ _ _ _ _ κ H _ _ L J R hb hsep hrig hi hres ψ t W
  have supp : ¬ H.EmptyProper J W → S.Proper ψ ∧ t = G.P.t ψ := by
    intro h
    obtain ⟨s, r, hs, b, v, fits, hr⟩ := hres t (G.P.c ψ) h
    obtain ⟨_, _, ξ, heq, ht, hc⟩ := (heckeBlocks G.P hsep t (G.P.c ψ)).2.2.1 s r hs
    have eq : ξ = ψ := hrig.injective hc
    subst ξ
    refine ⟨⟨?_, s + v, b, ?_, ?_, fits⟩, ht.symm⟩
    · intro he
      exact h ((ellipticSupport G.P R hb hsep hrig ψ he t).2.2 H J G.T.transfer.val hi).1
    · have pos := hs.1
      intro hz
      have hzero : s = 0 := by
        have hc := congrArg Multiset.card hz
        simp only [Multiset.card_add, Multiset.card_zero] at hc
        exact Multiset.card_eq_zero.mp (by omega)
      rw [hzero] at pos
      simp [degree] at pos
    · rw [heq, hr]
      unfold dual
      rw [Multiset.map_add]
      ac_rfl
  refine ⟨supp, fun bad => ?_⟩
  have empty : H.EmptyProper J W := by
    by_contra hn
    exact bad.elim (fun h => h (supp hn).1) (fun h => h (supp hn).2)
  exact ⟨empty, H.remainder_eq_zero J W empty⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
