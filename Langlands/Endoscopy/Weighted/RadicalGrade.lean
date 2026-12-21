import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Integration along the radical of an inflated grade test -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory
open scoped Classical

universe u l m a d b

/-- Integration on the radical becomes a finite average times the volume
of the radical lattice. Both orientations of a finite filtration give the
volume relative to depth zero from the orders of its successive grades. -/
def RadicalGradeStatement : Prop :=
  ∀ {U : Type u} [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    [T2Space U] [MeasurableSpace U] [BorelSpace U] (dN : Measure U) [dN.IsAddHaarMeasure],
  (∀ {L : Type l} [AddCommGroup L] {M : Type m} [AddCommGroup M]
      (e : M →+ L) (f : U →+ L) (T : AddSubgroup L) (P : AddSubgroup M) (S : AddSubgroup U),
    (∀ y n, e y + f n ∈ T ↔ y ∈ P ∧ n ∈ S) →
    ∀ {A : Type a} [AddCommGroup A] [Finite A] {D : Type d} [AddCommGroup D] [Finite D]
      {B : Type b} [AddCommGroup B] [Fintype B] (i : D →+ A) (j : B →+ A)
      (p : T →+ A) (q : P →+ D) (r : S →+ B),
    Function.Surjective r →
    (∀ b : B, let C := {n : U | ∃ h : n ∈ S, r ⟨n, h⟩ = b}
              IsOpen C ∧ IsCompact C) →
    (∀ (y : P) (n : S) (h : e y.val + f n.val ∈ T),
      p ⟨e y.val + f n.val, h⟩ = i (q y) + j (r n)) →
    ∀ (ψ : A → ℂ),
      let rea := fun x : L => if h : x ∈ T then ψ (p ⟨x, h⟩) else 0
      let avg := fun z : D => (Fintype.card B : ℂ)⁻¹ * ∑ b : B, ψ (i z + j b)
      let reaM := fun y : M => if h : y ∈ P then avg (q ⟨y, h⟩) else 0
      ∀ y : M, Integrable (fun n => rea (e y + f n)) dN ∧
        (∫ n, rea (e y + f n) ∂dN) = (dN.real (S : Set U) : ℂ) * reaM y) ∧
  ∀ (k : ℕ) (S : ℕ → AddSubgroup U),
    (∀ i ≤ k, IsOpen (S i : Set U) ∧ IsCompact (S i : Set U)) →
    ∀ (B : Fin k → Type b) [∀ i, AddCommGroup (B i)] [∀ i, Fintype (B i)]
      (r : ∀ i : Fin k, S i.val →+ B i),
    (∀ i, Function.Surjective (r i)) →
    (∀ i : Fin k, S (i.val + 1) ≤ S i.val) →
    (∀ (i : Fin k) (n : S i.val), r i n = 0 ↔ n.val ∈ S (i.val + 1)) →
    let v := fun i => dN.real (S i : Set U)
    let c := ∏ i : Fin k, (Fintype.card (B i) : ℝ)
    v 0 / v k = c ∧ v k / v 0 = c⁻¹

end Langlands.Endoscopy.Weighted
