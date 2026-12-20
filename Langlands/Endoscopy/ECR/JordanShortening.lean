import Langlands.Endoscopy.Packet.ComponentDescent
import Langlands.Endoscopy.Packet.Pairing

/-! # Projection of component groups when a repeated Jordan block is shortened -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet Packet.BlockProjection
open scoped Classical
variable {W ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Change only the distinguished label. The pair with length zero is used
only to decide which indices disappear. -/
def shortenLabel (b c : W × ℕ) : W × ℕ := if c = b then (b.1,b.2 - 2) else c

/-- The good occurrences in two parameters, before and after replacing every
copy of `b`. Each retained occurrence has its own index, even after a collision. -/
structure JordanShortening (P : GoodFamily ι) (Q : GoodFamily κ) (b : W × ℕ) where
  length : 1 < b.2
  label : ι → W × ℕ
  pos : ∀ i, 0 < (label i).2
  dim : W → ℕ
  f : κ ↪ ι
  missing : ∀ i, i ∉ Set.range f ↔ label i = b ∧ b.2 = 2
  source : ∀ i j, P.iso.r i j ↔ label i = label j
  target : ∀ i j, Q.iso.r i j ↔ shortenLabel b (label (f i)) = shortenLabel b (label (f j))
  before : ∀ i, P.dim i = dim (label i).1 * (label i).2
  after : ∀ i, Q.dim i = dim (label (f i)).1 * (shortenLabel b (label (f i))).2

namespace JordanShortening
variable {P : GoodFamily ι} {Q : GoodFamily κ} {b : W × ℕ} (A : JordanShortening P Q b)

theorem respects : Respects A.f P Q := by
  intro i j hij
  have he := (A.source i j).mp hij
  have iff : i ∉ Set.range A.f ↔ j ∉ Set.range A.f := by rw [A.missing,A.missing,he]
  by_cases hi : i ∈ Set.range A.f
  · have hj := not_not.mp (mt iff.mpr (not_not.mpr hi))
    obtain ⟨i,rfl⟩ := hi
    obtain ⟨j,rfl⟩ := hj
    rw [project_e,project_e]
    exact Q.gen_eq ((A.target i j).mpr (congrArg (shortenLabel b) he))
  · rw [project_missing _ hi,project_missing _ (iff.mp hi)]

/-- On every retained occurrence the dimension changes by an even number. -/
theorem parity (j : κ) : (Q.dim j : ZMod 2) = P.dim (A.f j) := by
  rw [A.after,A.before,shortenLabel]
  split
  · next h =>
      rw [h]
      have hn : b.2 - 2 + 2 = b.2 := Nat.sub_add_cancel A.length
      have he := congrArg (Nat.cast : ℕ → ZMod 2) hn
      simp only [Nat.cast_add, Nat.cast_ofNat, CharTwo.two_eq_zero, add_zero] at he
      simp only [Nat.cast_mul, he]
  · rfl

theorem det (x : Packet.A ι) : Q.det (project A.f x) = P.det x := by
  have h (i : ι) : Q.det (project A.f (e i)) = P.det (e i) := by
    by_cases hi : i ∈ Set.range A.f
    · obtain ⟨j,rfl⟩ := hi
      rw [project_e]
      simpa [GoodFamily.det,dimParity,e] using A.parity j
    · obtain ⟨hb,hl⟩ := (A.missing i).mp hi
      rw [project_missing _ hi,map_zero]
      simp [GoodFamily.det,dimParity,e,A.before,hb,hl,CharTwo.two_eq_zero]
  have hx : x = ∑ i, x i • e i := by funext j; simp [Finset.sum_apply,e]
  rw [hx]
  simp only [map_sum,map_smul,h]

/-- The two obstructions at length two and at a collision with the lower block. -/
def Exceptional (χ : AddChar P.Full ℂ) : Prop :=
  (b.2 = 2 ∧ ∃ i, A.label i = b ∧ χ (P.gen i) = -1) ∨
  (2 < b.2 ∧ ∃ i j, A.label i = b ∧ A.label j = (b.1,b.2 - 2) ∧ χ (P.gen i) ≠ χ (P.gen j))

private theorem sign (χ : AddChar P.Full ℂ) (i : ι) : χ (P.gen i) = 1 ∨ χ (P.gen i) = -1 := by
  apply sq_eq_one_iff.mp
  have he : e i + e i = 0 := funext fun k => CharTwo.add_self_eq_zero (e i k)
  rw [GoodFamily.gen,sq,← AddChar.map_add_eq_mul,← map_add,he,map_zero,AddChar.map_zero_eq_one]

theorem descendable_iff (χ : AddChar P.Full ℂ) :
    Descendable χ A.f Q ↔ ¬ A.Exceptional χ := by
  constructor
  · rintro ⟨hm,hg⟩ (⟨hl,i,hi,hχ⟩ | ⟨hl,i,j,hi,hj,hχ⟩)
    · rw [hm i ((A.missing i).mpr ⟨hi,hl⟩)] at hχ
      norm_num at hχ
    · have hr (k : ι) : k ∈ Set.range A.f := by
        by_contra hn
        exact (Nat.ne_of_gt hl) ((A.missing k).mp hn).2
      obtain ⟨i,rfl⟩ := hr i
      obtain ⟨j,rfl⟩ := hr j
      apply hχ
      apply hg
      apply (A.target i j).mpr
      have hn : (b.1,b.2 - 2) ≠ b := by
        intro h
        have : b.2 - 2 = b.2 := congrArg Prod.snd h
        omega
      simp [shortenLabel,hi,hj,hn]
  · intro h
    constructor
    · intro i hi
      obtain ⟨hb,hl⟩ := (A.missing i).mp hi
      exact (sign χ i).resolve_right fun hχ => h (.inl ⟨hl,i,hb,hχ⟩)
    · intro i j hij
      have he := (A.target i j).mp hij
      have equal {i j : ι} (hij : A.label i = A.label j) : χ (P.gen i) = χ (P.gen j) :=
        congrArg χ (P.gen_eq ((A.source i j).mpr hij))
      have lower {i j : κ} (hi : A.label (A.f i) = b) (hj : A.label (A.f j) = (b.1,b.2-2)) :
          χ (P.gen (A.f i)) = χ (P.gen (A.f j)) := by
        have hl : 2 < b.2 := by have := A.pos (A.f j); rw [hj] at this; exact Nat.lt_of_sub_pos this
        exact Classical.byContradiction fun hn => h (.inr ⟨hl,_,_,hi,hj,hn⟩)
      unfold shortenLabel at he
      split_ifs at he with hi hj
      · exact equal (hi.trans hj.symm)
      · exact lower hi he.symm
      · exact (lower ‹A.label (A.f j) = b› he).symm
      · exact equal he

theorem descends_iff (χ : AddChar P.Full ℂ) :
    CharacterDescends A.respects.quotient.toAddMonoidHom χ ↔ ¬ A.Exceptional χ := by
  rw [← A.descendable_iff,← A.respects.factor_iff]
  refine ⟨?_, fun h => h.exists⟩
  rintro ⟨ψ,hψ⟩
  refine ⟨ψ,hψ,fun φ hφ => ?_⟩
  ext x
  obtain ⟨y,rfl⟩ := A.respects.surjective x
  exact (hφ y).symm.trans (hψ y)

end JordanShortening
end Langlands.Endoscopy.ECR
