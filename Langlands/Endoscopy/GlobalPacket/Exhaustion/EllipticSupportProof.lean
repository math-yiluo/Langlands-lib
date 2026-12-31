import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticSupport
import Langlands.Stabilization.Global.HeckeInductionProof
import Langlands.Stabilization.Global.HeckeBlocksProof
import Langlands.Stabilization.Global.HeckeSplitProof

/-! # The block obstruction to proper induction at an elliptic label -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open scoped CategoryTheory.MonObj Classical
open Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u

private theorem split_blocks {C : CuspidalData.{u}} {s r : FormalSum C.Class}
    (he : Elliptic C (s + r)) : Elliptic C s ∧ Elliptic C r ∧ Disjoint s r := by
  obtain ⟨hs, hr, hd⟩ := Multiset.nodup_add.mp he.1
  exact ⟨⟨hs, fun b hb => he.2 b (Multiset.mem_add.mpr (.inl hb))⟩,
    ⟨hr, fun b hb => he.2 b (Multiset.mem_add.mpr (.inr hb))⟩, hd⟩

private theorem not_levi {C : CuspidalData.{u}} {s r : FormalSum C.Class}
    (h : 0 < degree s) : ¬ Elliptic C (s + dual C s + r) := by
  intro he
  obtain ⟨hs, _, hd⟩ := split_blocks (split_blocks he).1
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (show s ≠ 0 from by
    rintro rfl
    simp [degree] at h)
  exact Multiset.disjoint_left.mp hd hb (Multiset.mem_map.mpr ⟨b, hb, hs.2 b hb⟩)

theorem ellipticSupport : EllipticSupportStatement.{u} := by
  intro F _ _ K _ _ _ C n Z Φ R hb hsep hrig ψ he t
  have blocks := heckeBlocks Φ hsep t (Φ.c ψ)
  have noLevi : ¬ Φ.LeviSource R t (Φ.c ψ) := by
    intro source
    obtain ⟨s, r, hsr⟩ := ((heckeInduction.{u,0,0} heckeBlocks Φ R hb hsep).2 t (Φ.c ψ)).2.1 source
    obtain ⟨_, _, ψ₁, heq, _, hc⟩ := blocks.2.2.1 s r hsr
    have eq : ψ₁ = ψ := hrig.injective hc
    subst ψ₁
    rw [heq] at he
    exact not_levi hsr.1 he
  refine ⟨?_, noLevi, ?_⟩
  · intro s r hsr
    obtain ⟨_, _, ψ₁, heq, ht, hc⟩ := blocks.2.1 s r hsr
    have eq : ψ₁ = ψ := hrig.injective hc
    subst ψ₁
    rw [heq] at he
    exact ⟨ht.symm, heq, split_blocks he⟩
  · intro X _ _ A _ _ _ _ _ κ H _ _ S J q hi T
    have hempty : H.EmptyProper J T := by
      intro a ha j
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact noLevi (H.sources Φ R J q hi t (Φ.c ψ) a ha j ⟨b, hb⟩)
    exact ⟨hempty, H.remainder_eq_zero J T hempty⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
