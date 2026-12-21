import Langlands.Endoscopy.CoTempered.MixedDiagonalRows
import Langlands.Endoscopy.CoTempered.MixedRowLabels
import Langlands.Endoscopy.CoTempered.MixedSegmentSigned
import Langlands.Endoscopy.CoTempered.MixedSignedStatement

/-! # Reduction of the signed comparison to ordinary Langlands labels and tempered rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.RowContext
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open Langlands.Classification.SegmentCenter Aubert.ActualCutComplex
universe u t l
set_option maxHeartbeats 2600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (r : RowContext.{u,t,l} F E)

/-- Ordinary multisegment data for the associated Artin parameters. The last
condition uses the same centered segment for the two labels and the swapped base. -/
structure Labels where
  label : ∀ {a : ℕ}, ARep nonarchimedean (weilSubgroup F E) a →
    (fieldData F E).Multisegment.{max u l,u}
  head : ∀ {n : ℕ} {d : Fin n → ℕ} (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)),
    (∀ i, 0 < d i) → ∀ x : r.Row X, (∑ i, label (X i)).IsLanglandsHead x.rep
  centered : ∀ {a : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) a),
    0 < a → TemperedA A → ∀ C ∈ label A, HasCenter C 0
  shape : ∀ {a : ℕ} {A : ARep nonarchimedean (weilSubgroup F E) a} (s : Shape A)
      (base : r.Row (fun _ : Fin 1 => swapRep s.base)),
    ∃ g : SegmentRow.{u,l} base.rep, HasCenter g.seg 0 ∧
      label A = g.sourceLabel ∧ label (diagonalD A) = g.diagonalLabel

namespace Labels
variable {r} (w : r.Labels)

theorem centeredSum {n : ℕ} {d : Fin n → ℕ}
    (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
    (hd : ∀ i, 0 < d i) (ht : ∀ i, TemperedA (X i)) :
    ∀ C ∈ ∑ i, w.label (X i), HasCenter C 0 := by
  refine Finset.sum_induction _ (fun M => ∀ C ∈ M, HasCenter C 0) ?_ ?_
    (fun i _ => w.centered (X i) (hd i) (ht i))
  · intro A B hA hB C hC
    exact (Multiset.mem_add.mp hC).elim (hA C) (hB C)
  · simp

theorem singleton {d : Fin 1 → ℕ}
    (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) (k : Fin 1) :
    ∑ i, w.label (X i) = w.label (X k) := by
  rw [Fintype.sum_unique,Subsingleton.elim (default : Fin 1) k]

theorem split {m : ℕ} {d : Fin (m+1) → ℕ}
    (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) (k : Fin (m+1)) :
    ∑ i, w.label (X i) = (∑ j, w.label (X (k.succAbove j))) + w.label (X k) := by
  rw [Fin.sum_univ_succAbove _ k,add_comm]

theorem splitDiagonal {m : ℕ} {d : Fin (m+1) → ℕ}
    (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) (k : Fin (m+1)) :
    ∑ i, w.label (diagonalAt X k i) =
      (∑ j, w.label (X (k.succAbove j))) + w.label (diagonalD (X k)) := by
  rw [w.split (diagonalAt X k) k]
  simp [diagonalAt,Fin.succAbove_ne]

end Labels

/-- Both arities of the signed comparison, with the ordinary correspondence
input separated from the tempered and product comparisons. -/
theorem mixedSigned (op : TerminalProductStatement.{u,l}) (rows : ArthurRowStatement.{u,t,l})
    (tempered : ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
      (r : RowContext.{u,t,l} F E), r.TemperedComparison)
    (labels : ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
      (r : RowContext.{u,t,l} F E), Nonempty r.Labels) : MixedSignedStatement.{u,t,l} := by
  constructor
  · intro p hp F E lift hbase ψ μ hμ d X k ε hpar s hd σ hσ hc htriv ψW hinv c hfull
      tgt sub base he h₀ src β ez
    let r : RowContext.{u,t,l} F E := ⟨lift,hbase,σ,hσ,hc,htriv,ψW,hinv,c,hfull⟩
    obtain ⟨w⟩ := labels r
    obtain ⟨g,hg,hy,hx⟩ := w.shape s base
    obtain ⟨diag,ex⟩ := r.diagonal rows (tempered r) (X := X) (ε := ε) k hpar
      (fun i hi => (hi (Subsingleton.elim i k)).elim) hd sub
    have Hx := w.head (diagonalAt X k) hd diag
    have Hy := w.head X hd src
    rw [w.singleton (diagonalAt X k) k, show diagonalAt X k k = diagonalD (X k) by
      simp [diagonalAt], hx] at Hx
    rw [w.singleton X k,hy] at Hy
    obtain ⟨models⟩ := g.singleModels diag src hg h₀ Hx Hy
    exact g.signedSingle op he lift hc sub tgt ex ez h₀ models
  · intro p hp F E lift hbase ψ μ hμ m d X k ε hpar ht s hd σ hσ hc htriv ψW hinv c hfull
      tgt sub hat low base ha hb h he h₀ src β ez
    let r : RowContext.{u,t,l} F E := ⟨lift,hbase,σ,hσ,hc,htriv,ψW,hinv,c,hfull⟩
    obtain ⟨w⟩ := labels r
    obtain ⟨g,hg,hy,hx⟩ := w.shape s base
    obtain ⟨diag,ex⟩ := r.diagonal rows (tempered r) (X := X) (ε := ε) k hpar ht hd sub
    obtain ⟨iso,uQ⟩ := r.isolated rows (tempered r) (A := X k) (ε := ε) (hpar k) (hd k) low
    let P := fun j : Fin m => X (k.succAbove j)
    have hp' : ∀ j, r.Parity (P j) ε := fun j => hpar _
    have ht' : ∀ j, TemperedA (P j) := fun j => ht _ (Fin.succAbove_ne k j)
    have hd' : ∀ j : Fin m, 0 < d (k.succAbove j) := fun j => hd _
    obtain ⟨res⟩ := r.existsRow rows (X := P) hp' ha
    have uP := r.ordinary (tempered r) hp' ht' hd' res hat
    have hP := w.head P hd' res
    have hM := w.centeredSum P hd' ht'
    have Hi := w.head (fun _ : Fin 1 => diagonalD (X k)) (fun _ => hd k) iso
    rw [w.singleton (fun _ : Fin 1 => diagonalD (X k)) 0,hx] at Hi
    obtain ⟨j⟩ := g.kernelEquiv iso hg h₀ Hi
    have Hx := w.head (diagonalAt X k) hd diag
    have Hy := w.head X hd src
    rw [w.splitDiagonal X k,hx] at Hx
    rw [w.split X k,hy] at Hy
    have f := (add_comm _ _).trans h
    obtain ⟨models⟩ := g.familyModels diag src hg ha hb h₀ f hP hM Hx Hy
    exact g.signedFamily op he lift hc sub tgt ex ez res hat iso low ha hb h h₀ f
      hP hM hg uP uQ j models

end Langlands.Endoscopy.CoTempered.MixedOperators.RowContext
