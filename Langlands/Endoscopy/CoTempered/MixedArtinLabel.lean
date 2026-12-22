import Langlands.Endoscopy.CoTempered.MixedBlockSum
import Langlands.Endoscopy.CoTempered.MixedTraceSum

/-! # Additive Artin labels on the given GL rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open Langlands.Correspondence
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))
    {n k : ℕ} {d : Fin k → ℕ}

/-- The multisegment from the Artin convention, extended by zero in rank zero. -/
def artinLabel (φ : LRep nonarchimedean (weilSubgroup F E) n) :
    (fieldData F E).Multisegment.{max u l,u} :=
  if h : 0 < n then (BlockLabel.exists_label c₀
    (artinWD _ h (changeWeil (standaloneWeilEquiv F E) φ))).choose else 0

/-- The label of a single A-parameter from its associated L-parameter. -/
abbrev rowLabel (A : ARep nonarchimedean (weilSubgroup F E) n) :=
  artinLabel c₀ (associatedArtinRep A)

theorem artinLabel_spec (φ : LRep nonarchimedean (weilSubgroup F E) n) (h : 0 < n) :
    BlockLabel c₀ (artinWD _ h (changeWeil (standaloneWeilEquiv F E) φ)) (artinLabel c₀ φ) := by
  erw [artinLabel,dite_eq_left h]
  exact (BlockLabel.exists_label _ _).choose_spec

theorem artinLabel_degree (φ : LRep nonarchimedean (weilSubgroup F E) n) :
    (artinLabel c₀ φ).degree = n := by
  by_cases hn : 0 < n
  · exact (artinLabel_spec c₀ φ hn).degree
  · erw [artinLabel,dite_eq_right hn,Nat.eq_zero_of_not_pos hn]
    rfl

/-- Compute the label of a sum from traces on all pairs of Weil and Deligne elements. -/
theorem artinLabel_sum (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (X : ∀ i, LRep nonarchimedean (weilSubgroup F E) (d i)) (hd : ∀ i, 0 < d i)
    (ht : ∀ w b, Matrix.trace (φ.val (w,b)).val = ∑ i, Matrix.trace ((X i).val (w,b)).val) :
    artinLabel c₀ φ = ∑ i, artinLabel c₀ (X i) := by
  have hr : n = ∑ i, d i := by
    have h : Matrix.trace (φ.val 1).val = ∑ i, Matrix.trace ((X i).val 1).val := ht 1 1
    exact Nat.cast_injective (R := ℂ) (by simpa using h)
  subst n
  by_cases hn : 0 < ∑ i, d i
  · obtain ⟨e⟩ := TraceSum.of_trace.{u,t} F E
      (fun i => changeWeil (standaloneWeilEquiv F E) (X i))
      (changeWeil (standaloneWeilEquiv F E) φ) (fun w b => ht _ b)
    exact (artinLabel_spec c₀ φ hn).unique
      (BlockLabel.artinSum hd hn _ _ (fun i => artinLabel_spec c₀ (X i) (hd i)) e)
  · have h : IsEmpty (Fin k) := ⟨fun i => hn ((hd i).trans_le
      (Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))⟩
    erw [artinLabel,dite_eq_right hn,Finset.sum_of_isEmpty]

theorem artinLabel_congr {m : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (ρ : LRep nonarchimedean (weilSubgroup F E) m) (hm : 0 < m)
    (ht : ∀ w b, Matrix.trace (φ.val (w,b)).val = Matrix.trace (ρ.val (w,b)).val) :
    artinLabel c₀ φ = artinLabel c₀ ρ := by
  have hs := artinLabel_sum c₀ φ (fun _ : Fin 1 => ρ) (fun _ => hm)
    (fun w b => by simpa using ht w b)
  simpa using hs

/-- Additivity of the ordinary labels for the representation specified by the row. -/
theorem HasParameter.rowLabelHead {c : FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)}
    {π : MixedSign.Space.{u,max u l} F E (∑ i, d i)} {h : 0 < ∑ i, d i}
    (hp : HasParameter c Y π h) (hc : IsAssemblyOf _ c₀ c) (hd : ∀ i, 0 < d i) :
    (∑ i, rowLabel c₀ (Y i)).IsLanglandsHead π := by
  apply hp.head hc
  intro φ hφ
  let X := fun i => changeWeil (standaloneWeilEquiv F E) (associatedArtinRep (Y i))
  obtain ⟨e⟩ := TraceSum.of_trace.{u,t} F E X φ hφ
  exact BlockLabel.artinSum hd h X φ (fun i => artinLabel_spec c₀ _ (hd i)) e

end Langlands.Endoscopy.CoTempered.MixedOperators
