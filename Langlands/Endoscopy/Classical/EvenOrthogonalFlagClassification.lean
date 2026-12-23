import Langlands.Endoscopy.Classical.EvenOrthogonalSplitParabolics
import Langlands.Endoscopy.Classical.EvenOrthogonalSplitPlane
import Langlands.Endoscopy.CoTempered.FlagMaximality

/-! # Isotropic flags and maximality for the connected even orthogonal groups -/

noncomputable section
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open Comparison Cuts CoTempered EpsilonHermitianForm Aubert.General
open scoped PadicPoints
universe u
variable {m : ℕ}

namespace Split
section Field
variable {F : Type u} [Field F] [CharZero F] {d : Fˣ} (z : {w : F // w ^ 2 = d.val})

/-- The two distinct completions meet in the final common space. -/
theorem inf_completion (m : ℕ) :
    completion m z.val ⊓ completion m (-z.val) = flag m F m := by
  obtain ⟨ha, _, hne, _⟩ := (flagStatement F m d).2.2 z.val z.property
  have hb := ((flagStatement F m d).2.2 (-z.val) (by rw [neg_sq, z.property])).1
  have hc := ((flagStatement F m d).1 m le_rfl).1
  let I := completion m z.val ⊓ completion m (-z.val)
  have h : flag m F m ≤ I := le_inf le_sup_left le_sup_left
  have hi : I ≤ completion m z.val := inf_le_left
  have h₁ := Submodule.finrank_mono h
  have h₂ := Submodule.finrank_mono hi
  have h₃ : Module.finrank F I ≠ Module.finrank F (completion m z.val) := by
    intro he
    have hle : completion m z.val ≤ completion m (-z.val) :=
      (Submodule.eq_of_le_of_finrank_eq hi he) ▸ (show I ≤ completion m (-z.val) from inf_le_right)
    exact hne (Submodule.eq_of_le_of_finrank_eq hle (ha.trans hb.symm))
  exact (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm

/-- In the special group the last common cut requires both terminal nodes. -/
theorem last_iff (g : special m d) :
    g.val ∈ (form m d).siegelParabolic (flag m F m) ↔
      ∀ b, g.val ∈ (form m d).siegelParabolic (completion m (side z b).val) := by
  constructor
  · exact fun h b => stabilizes_completion g.property h (side z b).property
  · intro h
    rw [← inf_completion z m]
    apply mem_siegelParabolic_of_le
    intro x hx
    exact ⟨apply_mem_of_mem_siegelParabolic (h false) hx.1,
      apply_mem_of_mem_siegelParabolic (h true) hx.2⟩

/-- The standard nodes selected by a flag, including both terminals for a cut at `m`. -/
def flagNodes (s : StandardFlag m d) : Set (Node m)
  | .inl i => i.val + 1 ∈ s.cuts.ends
  | .inr b => m ∈ s.cuts.ends ∨ side z b ∈ s.wing

/-- Every subset of nodes can be encoded by a chain and at most one completion. -/
theorem flagNodes_surjective (hm : 0 < m) : Function.Surjective (flagNodes (m := m) z) := by
  intro S
  let c : Cuts m := {
    ends := (Finset.Icc 1 m).filter fun k =>
      (k = m ∧ Sum.inr false ∈ S ∧ Sum.inr true ∈ S) ∨
        ∃ i : Fin (m-1), i.val+1 = k ∧ Sum.inl i ∈ S
    bounds := fun _ hk => Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1 }
  let w := if Sum.inr false ∈ S then some (side z false)
    else if Sum.inr true ∈ S then some (side z true) else none
  refine ⟨⟨c,w⟩, ?_⟩
  have hm' : m ∈ c.ends ↔ Sum.inr false ∈ S ∧ Sum.inr true ∈ S := by
    have h (i : Fin (m-1)) : i.val+1 ≠ m := by omega
    simp [c, Finset.mem_Icc, show 1 ≤ m from hm, h]
  ext (i | b)
  · change i.val + 1 ∈ c.ends ↔ Sum.inl i ∈ S
    have hi : i.val+1 < m := by omega
    simp [c, Finset.mem_Icc, hi.le, hi.ne, Fin.val_inj]
  · change (m ∈ c.ends ∨ side z b ∈ w) ↔ Sum.inr b ∈ S
    rw [hm']
    cases b <;> by_cases hf : Sum.inr false ∈ S <;> by_cases ht : Sum.inr true ∈ S <;>
      simp [w, hf, ht]

end Field
end Split

attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {d : K.Carrierˣ}
local notation "𝕂" => K.Carrier
local notation "G" => points m d

namespace Split
variable (hm : 0 < m) (z : {w : K.Carrier // w ^ 2 = d.val})

theorem stabilizer_eq (s : StandardFlag m d) :
    (standardFlags K hm z).stabilizer (flagNodes z s) = (standardParabolic K s).P := by
  ext x
  obtain ⟨g,rfl⟩ := (specialEquiv m d).surjective x
  rw [CoTempered.RationalRealization.StandardFlags.mem_stabilizer, flag_mem_iff]
  change (∀ i ∈ flagNodes z s, specialEquiv m d g ∈ (standardParabolic K (nodeFlag z i)).P) ↔ _
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k hk
      obtain ⟨hk₀,hkm⟩ := s.cuts.bounds k hk
      rcases hkm.eq_or_lt with rfl | hlt
      · exact (last_iff z g).mpr fun b => (terminal_mem_iff K _ g).mp (h (.inr b) (.inl hk))
      · let i : Fin (m-1) := ⟨k-1, by omega⟩
        have he : (commonIndex i).val + 1 = k := Nat.sub_add_cancel hk₀
        rw [← he]
        apply (common_mem_iff K _ g).mp
        apply h (.inl i)
        change (commonIndex i).val + 1 ∈ s.cuts.ends
        rwa [he]
    · intro w hw
      obtain ⟨b,rfl⟩ := (side z).surjective w
      exact (terminal_mem_iff K _ g).mp (h (.inr b) (.inr hw))
  · rintro ⟨hc,hw⟩ (i | b) hi
    · exact (common_mem_iff K _ g).mpr (hc _ hi)
    · apply (terminal_mem_iff K _ g).mpr
      rcases hi with h | h
      · exact (last_iff z g).mp (hc m h) b
      · exact hw _ h

theorem parabolic_iff (P : Subgroup G) :
    P ∈ (parabolics K hm z).parabolic ↔ ∃ (s : StandardFlag m d) (g : G),
      P = conjugateSubgroup g (standardParabolic K s).P := by
  refine ((standardFlags K hm z).parabolic_iff P).trans ?_
  constructor
  · rintro ⟨S, g, rfl⟩
    obtain ⟨s, rfl⟩ := flagNodes_surjective z hm S
    exact ⟨s, g, by rw [stabilizer_eq]⟩
  · rintro ⟨s, g, rfl⟩
    exact ⟨flagNodes z s, g, by rw [stabilizer_eq]⟩

theorem flag_maximal_iff (s : StandardFlag m d) (g : G) :
    Maximal (fun Q => Q ∈ (parabolics K hm z).parabolic ∧ Q ≠ ⊤)
      (conjugateSubgroup g (standardParabolic K s).P) ↔ ∃ i, flagNodes z s = {i} := by
  rw [← stabilizer_eq K hm z s]
  exact (standardFlags K hm z).conjugate_stabilizer_maximal_iff _ _

theorem not_maximal_of_last (s : StandardFlag m d) (h : m ∈ s.cuts.ends) (g : G) :
    ¬ Maximal (fun Q => Q ∈ (parabolics K hm z).parabolic ∧ Q ≠ ⊤)
      (conjugateSubgroup g (standardParabolic K s).P) := by
  rw [flag_maximal_iff]
  rintro ⟨i,hi⟩
  have e (b : Bool) : Sum.inr b = i := Set.mem_singleton_iff.mp (hi ▸
    (show Sum.inr b ∈ flagNodes z s from Or.inl h))
  exact Bool.false_ne_true (Sum.inr.inj ((e false).trans (e true).symm))

end Split

namespace Binary
variable (hd : ¬ IsSquare d.val)

theorem flag_maximal_iff (s : StandardFlag m d) (g : G) :
    Maximal (fun Q => Q ∈ (parabolics K m d hd).parabolic ∧ Q ≠ ⊤)
      (conjugateSubgroup g (standardParabolic K s).P) ↔ ∃ i, s.cuts.indices = {i} := by
  rcases s with ⟨c, _ | w⟩
  · rw [← stabilizer_eq K m d hd c]
    exact (standardFlags K m d hd).conjugate_stabilizer_maximal_iff _ _
  · exact (hd ⟨w.val, by rw [← pow_two, w.property]⟩).elim

end Binary
end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
