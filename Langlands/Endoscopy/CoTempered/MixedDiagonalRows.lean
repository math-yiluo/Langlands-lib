import Langlands.Endoscopy.CoTempered.MixedRows
import Langlands.Endoscopy.CoTempered.MixedRowSequence
import Langlands.Endoscopy.CoTempered.MixedArthurImage
import Langlands.Endoscopy.Parameter.DiagonalTransition

/-! # Tempered comparisons at the chosen occurrence of a family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
universe u t l
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Common choices used by all rows on both sides of the signed comparison. -/
structure RowContext (F : PadicField.{u} p) (E : Extension F) where
  lift : Option (QuadraticWeilLift F E)
  base : lift = none → E = baseExtension F
  σ : E.field ≃ₐ[F.Carrier] E.field
  square : σ * σ = 1
  continuous : letI := (fieldData F E).topology; Continuous σ
  trivial : σ = 1 ↔ lift = none
  ψ : AdditiveCharacter F E
  invariant : ∀ x, ψ (σ x) = ψ x
  c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))
  full : Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c

namespace RowContext
variable (r : RowContext.{u,t,l} F E) {n m : ℕ} {d : Fin n → ℕ}
    {X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)} {ε : ℂ}

abbrev Row (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) :=
  ArthurRow.{u,t,l} r.σ r.square r.ψ r.c X

abbrev Parity (A : ARep nonarchimedean (weilSubgroup F E) m) (ε : ℂ) :=
  HasParity (match r.lift with
    | none => ConjugationData.untwisted _
    | some q => q.aData) A.val ε

/-- The tempered input in terms of actual operators, with no segment choices. -/
def TemperedComparison : Prop :=
  ∀ {k : ℕ} {a : Fin k → ℕ} (Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (a i))
    {δ : ℂ}, (∀ i, r.Parity (Y i) δ) → (∀ i, TemperedA (Y i)) → (∀ i, 0 < a i) →
    ∀ (src : r.Row Y) (tgt : r.Row (fun i => swapRep (Y i))),
      TerminalSign (src.complex r.continuous) tgt.rep tgt.action (MixedCross.sign r.lift Y)

theorem parityDiagonal {A : ARep nonarchimedean (weilSubgroup F E) m} (h : r.Parity A ε) :
    r.Parity (diagonalD A) ε := by
  unfold Parity at *
  cases hl : r.lift <;> rw [hl] at h <;>
    obtain ⟨ha,B,⟨hb,hi⟩,hs⟩ := h <;>
    refine ⟨ha,B,⟨hb,?_⟩,hs⟩ <;>
    rintro ⟨⟨w,b⟩,a⟩ x y <;> exact hi ((w,b),b) x y

theorem existsRow (rows : ArthurRowStatement.{u,t,l})
    (hp : ∀ i, r.Parity (X i) ε) (hn : 0 < ∑ i, d i) : Nonempty (r.Row X) :=
  rows r.lift r.base X (fun i => ⟨ε,hp i⟩) hn r.σ r.square r.continuous r.trivial
    r.ψ r.invariant r.c r.full

theorem ordinary (t : r.TemperedComparison) (hp : ∀ i, r.Parity (X i) ε)
    (ht : ∀ i, TemperedA (X i)) (hd : ∀ i, 0 < d i)
    (src : r.Row X) (tgt : r.Row (fun i => swapRep (X i))) : src.OrdinarySwap tgt := by
  apply (src.ordinarySwap_iff tgt r.continuous).mpr
  exact ⟨MixedCross.sign r.lift X,pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0),
    t X hp ht hd src tgt⟩

/-- Diagonal restriction leaves the infinitesimal multiset, and hence the sign, unchanged. -/
theorem signDiagonal (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) (k : Fin n) :
    MixedCross.sign r.lift (diagonalAt X k) = MixedCross.sign r.lift X := by
  have h : (∑ i, infinitesimalClasses (aClassOf (diagonalAt X k i))) =
      ∑ i, infinitesimalClasses (aClassOf (X i)) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold diagonalAt
    split <;> rfl
  unfold MixedCross.sign
  rw [h]

theorem swapDiagonal (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) (k : Fin n) :
    Function.update (fun i => swapRep (X i)) k (diagonalA (X k)) =
      fun i => swapRep (diagonalAt X k i) := by
  funext i
  by_cases h : i = k
  · subst i
    simp [diagonalAt,diagonalA]
  · simp [h,diagonalAt]

private theorem compareEqual (t : r.TemperedComparison) (hp : ∀ i, r.Parity (X i) ε)
    (ht : ∀ i, TemperedA (X i)) (hd : ∀ i, 0 < d i)
    {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    (e : Y = fun i => swapRep (X i)) (src : r.Row X) (tgt : r.Row Y) :
    TerminalSign (src.complex r.continuous) tgt.rep tgt.action (MixedCross.sign r.lift X) := by
  subst Y
  exact t X hp ht hd src tgt

/-- Select a tempered diagonal source and compare to the prescribed updated row. -/
theorem diagonal (rows : ArthurRowStatement.{u,t,l}) (t : r.TemperedComparison)
    (k : Fin n) (hp : ∀ i, r.Parity (X i) ε) (ht : ∀ i, i ≠ k → TemperedA (X i))
    (hd : ∀ i, 0 < d i)
    (sub : r.Row (Function.update (fun i => swapRep (X i)) k (diagonalA (X k)))) :
    ∃ diag : r.Row (diagonalAt X k),
      TerminalSign (diag.complex r.continuous) sub.rep sub.action (MixedCross.sign r.lift X) := by
  have h : ∀ i, r.Parity (diagonalAt X k i) ε := by
    intro i
    unfold diagonalAt
    split
    · exact r.parityDiagonal (hp i)
    · exact hp i
  have h' : ∀ i, TemperedA (diagonalAt X k i) := by
    intro i
    unfold diagonalAt
    split
    · exact diagonalD_tempered _
    · exact ht i ‹_›
  obtain ⟨diag⟩ := r.existsRow rows h sub.pos
  refine ⟨diag,?_⟩
  rw [← r.signDiagonal X k]
  exact r.compareEqual t h h' hd (swapDiagonal X k) diag sub

/-- For the isolated diagonal factor the swapped parameter is definitionally
`diagonalA`. Only the ordinary comparison is needed here. -/
theorem isolated (rows : ArthurRowStatement.{u,t,l}) (t : r.TemperedComparison)
    {A : ARep nonarchimedean (weilSubgroup F E) m} (hp : r.Parity A ε) (hm : 0 < m)
    (low : r.Row (fun _ : Fin 1 => diagonalA A)) :
    ∃ iso : r.Row (fun _ : Fin 1 => diagonalD A), iso.OrdinarySwap low := by
  have h : ∀ _ : Fin 1, r.Parity (diagonalD A) ε := fun _ => r.parityDiagonal hp
  obtain ⟨iso⟩ := r.existsRow rows (X := fun _ : Fin 1 => diagonalD A) h low.pos
  exact ⟨iso,r.ordinary t h (fun _ => diagonalD_tempered A) (fun _ => hm) iso low⟩

end RowContext
end Langlands.Endoscopy.CoTempered.MixedOperators
