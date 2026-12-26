import Langlands.Endoscopy.GenericIntertwining.ClassicalSupportedCenter
import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocksProof

/-! # Integral elimination on the support of a central cocharacter -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Aubert.General CentralBlocks
open scoped Classical

universe u l g d

namespace CentralBlocks

variable {k : Kind} {n : ℕ} {L : Levi k n}

private def active (x : L.splitCenter) := Finset.univ.filter fun i => x.val i ≠ 0

private lemma active_iff {x : L.splitCenter} {i : Fin n} : i ∈ active x ↔ x.val i ≠ 0 := by
  simp [active]

/-- A block through an active coordinate can be subtracted integrally
without introducing a new active coordinate. -/
theorem generate_supported (S : AddSubgroup L.splitCenter) (x : L.splitCenter)
    (h : ∀ i, x.val i ≠ 0 → (⟨block L i,block_mem L i⟩ : L.splitCenter) ∈ S) : x ∈ S := by
  induction x using WellFounded.induction (measure fun z : L.splitCenter => (active z).card).wf with
  | h x ih =>
    by_cases hz : x = 0
    · exact hz ▸ S.zero_mem
    obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ 0 := by
      by_contra! he
      exact hz (Subtype.ext (funext he))
    let y : L.splitCenter := ⟨block L i,block_mem L i⟩
    have hp : y.val i = 1 := by
      have hn : coord L i ≠ -coord L i := by
        intro he
        have hxi : x.val i = -x.val i := congrFun he x
        omega
      simp [y,block,hn]
    let z := x - x.val i • y
    have hval (j : Fin n) : z.val j = x.val j - x.val i * y.val j := by
      simp [z]
    have hlt : active z ⊂ active x := by
      constructor
      · intro j hj
        rw [active_iff] at hj ⊢
        intro hj0
        have ha : coord L j ≠ coord L i := fun e => hi ((congrFun e x).symm.trans hj0)
        have hb : coord L j ≠ -coord L i := by
          intro e
          have hji : x.val j = -x.val i := congrFun e x
          omega
        exact hj (by rw [hval]; simp [y,hj0,block,ha,hb])
      · intro hsub
        have hh := active_iff.mp (hsub (active_iff.mpr hi))
        exact hh (by rw [hval,hp,mul_one,sub_self])
    have hm : z ∈ S := ih z (Finset.card_lt_card hlt) fun j hj =>
      h j (active_iff.mp (hlt.1 (active_iff.mpr hj)))
    have hy : y ∈ S := h i hi
    simpa [z] using S.add_mem hm (S.zsmul_mem hy (x.val i))

end CentralBlocks

theorem classicalSupportedCenter : ClassicalSupportedCenterStatement.{u,l,g,d} := by
  intro k n L B _ K _ _ G _ _ U D h t τ V _ _ π x hblock
  have h0 : Frame.eval h 0 t = 1 := map_zero (evaluation h t)
  let S : AddSubgroup L.splitCenter := {
    carrier := {y | ∀ v, π (Frame.eval h y t) v = ((τ y.val).toMul : ℂ) • v}
    zero_mem' := by
      intro v
      simp [h0]
    add_mem' := by
      intro y z hy hz v
      rw [eval_add, map_mul, Module.End.mul_apply, hz, map_smul, hy,
        AddSubgroup.coe_add, map_add, toMul_add, Units.val_mul, mul_smul, smul_comm]
    neg_mem' := by
      intro y hy v
      have he : Frame.eval h (-y) t * Frame.eval h y t = 1 := by
        rw [← eval_add, neg_add_cancel, h0]
      have hv := congrArg (fun m => π m v) he
      change π (Frame.eval h (-y) t * Frame.eval h y t) v = π 1 v at hv
      rw [map_mul, Module.End.mul_apply, hy, map_smul, map_one, Module.End.one_apply] at hv
      rw [AddSubgroup.coe_neg, map_neg, toMul_neg, Units.val_inv_eq_inv_val]
      exact (eq_inv_smul_iff₀ (Units.ne_zero _)).mpr hv }
  apply generate_supported S x
  intro i hi
  obtain ⟨m,hm,hπ⟩ := hblock i hi
  let y : L.splitCenter := ⟨block L i,block_mem L i⟩
  have he : Frame.eval h y t = m := by
    apply Subtype.ext
    apply h.1.1
    exact ((Frame.represents_eval h y).1 t).trans hm.symm
  intro v
  change π (Frame.eval h y t) v = _
  rw [he]
  exact hπ v

end Langlands.Endoscopy.GenericIntertwining
