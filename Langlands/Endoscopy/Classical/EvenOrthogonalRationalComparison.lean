import Langlands.Endoscopy.Classical.EvenOrthogonalFlagClassification

/-! # Uniform rational realization and comparison for connected even special orthogonal groups -/

noncomputable section
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open Cuts CoTempered Aubert.General
open scoped PadicPoints
universe u v

section Field
variable {F : Type u} [Field F] {m : ℕ} {d : Fˣ}

/-- A single common space, excluding the penultimate dimension in the split case,
or a single split completion in dimension at least four. -/
def MaximalFlag (s : StandardFlag m d) : Prop :=
  (∃ i : Fin m, (¬ IsSquare d.val ∨ i.val + 1 < m) ∧ s = commonFlag d i) ∨
  (0 < m ∧ ∃ w : {r : F // r ^ 2 = d.val}, s = terminalFlag m w)

private theorem flag_ext {s t : StandardFlag m d} (hc : s.cuts.indices = t.cuts.indices)
    (hw : s.wing = t.wing) : s = t := by
  have le {c e : Cuts m} (h : c.indices = e.indices) : c.ends ⊆ e.ends := by
    intro k hk
    exact ((forall_ends_iff c (fun j => j ∈ e.ends)).mpr
      (fun i hi => show i ∈ e.indices from h ▸ hi)) k hk
  have he := Finset.Subset.antisymm (le hc) (le hc.symm)
  rcases s with ⟨⟨a, _⟩, b⟩
  rcases t with ⟨⟨a', _⟩, b'⟩
  change a = a' at he
  change b = b' at hw
  subst a' b'
  rfl

private theorem common_indices (i : Fin m) : (commonFlag d i).cuts.indices = {i} := by
  ext j
  simp [commonFlag, single, indices, Fin.val_inj]

private theorem binary_criterion (hd : ¬ IsSquare d.val) (s : StandardFlag m d) :
    (∃ i, s.cuts.indices = {i}) ↔ MaximalFlag s := by
  have h : ∀ t : StandardFlag m d, t.wing = none := by
    rintro ⟨c, _ | w⟩
    · rfl
    · exact (hd ⟨w.val, by rw [← pow_two, w.property]⟩).elim
  constructor
  · rintro ⟨i, hi⟩
    exact Or.inl ⟨i, .inl hd, flag_ext (hi.trans (common_indices i).symm)
      ((h s).trans (h _).symm)⟩
  · rintro (⟨i, _, rfl⟩ | ⟨_,w,_⟩)
    · exact ⟨i, common_indices i⟩
    · exact (hd ⟨w.val, by rw [← pow_two, w.property]⟩).elim

namespace Split
variable [CharZero F] (z : {w : F // w ^ 2 = d.val})

private theorem nodes_ext {s t : StandardFlag m d} (hs : m ∉ s.cuts.ends)
    (ht : m ∉ t.cuts.ends) (h : flagNodes z s = flagNodes z t) : s = t := by
  apply flag_ext
  · ext i
    change i.val+1 ∈ s.cuts.ends ↔ i.val+1 ∈ t.cuts.ends
    by_cases hi : i.val+1 = m
    · simp [hi, hs, ht]
    · let j : Fin (m-1) := ⟨i.val, by omega⟩
      exact Set.ext_iff.mp h (.inl j)
  · have he (w : {r : F // r ^ 2 = d.val}) : w ∈ s.wing ↔ w ∈ t.wing := by
      obtain ⟨b,rfl⟩ := (side z).surjective w
      have e := Set.ext_iff.mp h (.inr b)
      change (m ∈ s.cuts.ends ∨ side z b ∈ s.wing) ↔ (m ∈ t.cuts.ends ∨ side z b ∈ t.wing) at e
      simpa [hs, ht] using e
    cases h₁ : s.wing with
    | none =>
      cases h₂ : t.wing with
      | none => rfl
      | some w => simpa [h₁, h₂] using he w
    | some w => exact ((he w).mp h₁).symm

private theorem nodes_nodeFlag (i : Node m) : flagNodes z (nodeFlag z i) = {i} := by
  ext j
  change flagNodes z (nodeFlag z i) j ↔ j ∈ ({i} : Set (Node m))
  cases i with
  | inl i =>
    have hi : m ≠ i.val + 1 := (commonIndex_lt i).ne'
    cases j <;> simp [flagNodes, nodeFlag, commonFlag, single, hi,
      commonIndex, Fin.val_inj]
  | inr b => cases j <;> simp [flagNodes, nodeFlag, terminalFlag, emptyCuts, eq_comm]

private theorem split_criterion (hm : 0 < m) (s : StandardFlag m d) :
    (∃ i, flagNodes z s = {i}) ↔ MaximalFlag s := by
  constructor
  · rintro ⟨i,hi⟩
    have hs : m ∉ s.cuts.ends := by
      intro h
      have e (b : Bool) : Sum.inr b = i := Set.mem_singleton_iff.mp (hi ▸
        (show Sum.inr b ∈ flagNodes z s from Or.inl h))
      exact Bool.false_ne_true (Sum.inr.inj ((e false).trans (e true).symm))
    have ht : m ∉ (nodeFlag z i).cuts.ends := by
      cases i with
      | inl i => exact fun h => (commonIndex_lt i).ne' (Finset.mem_singleton.mp h)
      | inr b => exact Finset.notMem_empty _
    have e := nodes_ext z hs ht (hi.trans (nodes_nodeFlag z i).symm)
    cases i with
    | inl j => exact Or.inl ⟨commonIndex j, .inr (commonIndex_lt j), e⟩
    | inr b => exact Or.inr ⟨hm, side z b, e⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨_, w, rfl⟩)
    · have hi' := hi.resolve_left (not_not.mpr ⟨z.val, by rw [← pow_two, z.property]⟩)
      let j : Fin (m-1) := ⟨i.val, by omega⟩
      exact ⟨.inl j, nodes_nodeFlag z (.inl j : Node m)⟩
    · obtain ⟨b,rfl⟩ := (side z).surjective w
      exact ⟨.inr b, nodes_nodeFlag z (.inr b : Node m)⟩

end Split
end Field

attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (m : ℕ) (d : K.Carrierˣ)
local notation "𝕂" => K.Carrier
local notation "G" => points m d

/-- The realization together with its description by matrix flags. -/
structure FlagSystem where
  system : ClassicalParabolics 𝕂 G
  realization : system.RationalRealization 𝕂
  flags : ∀ P : Subgroup G, P ∈ system.parabolic ↔ ∃ (s : StandardFlag m d) (g : G),
    P = conjugateSubgroup g (standardParabolic K s).P
  criterion : ∀ (s : StandardFlag m d) (g : G),
    Maximal (fun Q => Q ∈ system.parabolic ∧ Q ≠ ⊤)
      (conjugateSubgroup g (standardParabolic K s).P) ↔ MaximalFlag s

/-- The square class and the dimension determine the standard types. -/
def flagSystem : FlagSystem K m d := by
  by_cases hd : IsSquare d.val
  · let z : {w : 𝕂 // w ^ 2 = d.val} := ⟨hd.choose, by rw [pow_two, hd.choose_spec.symm]⟩
    cases m with
    | zero =>
      refine ⟨SplitPlane.parabolics K z, SplitPlane.rationalParabolics K z, ?_, ?_⟩
      · intro P
        rw [SplitPlane.parabolic_iff]
        constructor
        · rintro rfl
          exact ⟨terminalFlag 0 z, 1, by rw [SplitPlane.flag_top]; ext; simp⟩
        · rintro ⟨s, g, rfl⟩
          rw [SplitPlane.flag_top]
          ext; simp
      · intro s g
        rw [SplitPlane.flag_top]
        have ht : conjugateSubgroup g (⊤ : Subgroup (points 0 d)) = ⊤ := by ext; simp
        rw [ht]
        exact iff_of_false (fun h => h.1.2 rfl) (by simp [MaximalFlag])
    | succ n =>
      refine ⟨Split.parabolics K (Nat.succ_pos n) z, Split.rationalParabolics K (Nat.succ_pos n) z,
        Split.parabolic_iff K (Nat.succ_pos n) z, fun s g => ?_⟩
      exact (Split.flag_maximal_iff K (Nat.succ_pos n) z s g).trans
        (Split.split_criterion z (Nat.succ_pos n) s)
  · refine ⟨Binary.parabolics K m d hd, Binary.rationalParabolics K m d hd, ?_, fun s g => ?_⟩
    · intro P
      rw [Binary.parabolic_iff]
      constructor
      · rintro ⟨c,g,rfl⟩
        exact ⟨⟨c,none⟩, g, rfl⟩
      · rintro ⟨⟨c, _ | w⟩, g, rfl⟩
        · exact ⟨c, g, rfl⟩
        · exact (hd ⟨w.val, by rw [← pow_two, w.property]⟩).elim
    · exact (Binary.flag_maximal_iff K hd s g).trans (binary_criterion hd s)

def parabolics : ClassicalParabolics 𝕂 G := (flagSystem K m d).system

def rationalParabolics : (parabolics K m d).RationalRealization 𝕂 :=
  (flagSystem K m d).realization

def normalizedComparison : (rationalParabolics K m d).NormalizedComparison.{u,v} :=
  (rationalParabolics K m d).normalizedComparison

theorem parabolic_iff (P : Subgroup G) : P ∈ (parabolics K m d).parabolic ↔
    ∃ (s : StandardFlag m d) (g : G), P = conjugateSubgroup g (standardParabolic K s).P :=
  (flagSystem K m d).flags P

theorem flag_maximal_iff (s : StandardFlag m d) (g : G) :
    Maximal (fun Q => Q ∈ (parabolics K m d).parabolic ∧ Q ≠ ⊤)
      (conjugateSubgroup g (standardParabolic K s).P) ↔ MaximalFlag s :=
  (flagSystem K m d).criterion s g

theorem maximal_iff (P : Subgroup G) :
    Maximal (fun Q => Q ∈ (parabolics K m d).parabolic ∧ Q ≠ ⊤) P ↔
      ∃ (s : StandardFlag m d) (g : G), MaximalFlag s ∧
        P = conjugateSubgroup g (standardParabolic K s).P := by
  constructor
  · intro h
    obtain ⟨s,g,rfl⟩ := (parabolic_iff K m d P).mp h.1.1
    exact ⟨s, g, (flag_maximal_iff K m d s g).mp h, rfl⟩
  · rintro ⟨s,g,hs,rfl⟩
    exact (flag_maximal_iff K m d s g).mpr hs

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
