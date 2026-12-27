import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedGallery
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductProof

/-! # Returning directions and reflected epsilon factors -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive

namespace Langlands.RealReductive.RootArrangement.Labeling

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {Φ : RootArrangement W}
  {ι : Type*} (C : Φ.Labeling ι) (i j k : ι)

/-- The initial directions lost at the middle chamber but positive again at the end. -/
def returns : Finset W := by
  classical
  exact (C.crossings i j).filter fun α => α ∈ C.pos k

theorem mem_returns {α : W} : α ∈ C.returns i j k ↔
    (α ∈ C.pos i ∧ α ∉ C.pos j) ∧ α ∈ C.pos k := by
  classical
  simp only [returns, Finset.mem_filter, mem_crossings]

/-- A two-step product has an extra pair for each returning direction. -/
theorem prod_crossings_returns {M : Type*} [CommMonoid M] (f : W → M) :
    (∏ α ∈ C.crossings i j, f α) * (∏ α ∈ C.crossings j k, f α) =
    (∏ α ∈ C.crossings i k, f α) * ∏ α ∈ C.returns i j k, f α * f (-α) := by
  classical
  have h₁ : (C.crossings i j).filter (fun α => α ∉ C.pos k) =
      (C.crossings i k).filter (fun α => α ∉ C.pos j) := by
    ext α
    simp only [Finset.mem_filter, mem_crossings]
    tauto
  have h₂ : (C.crossings j k).filter (fun α => α ∈ C.pos i) =
      (C.crossings i k).filter (fun α => α ∈ C.pos j) := by
    ext α
    simp only [Finset.mem_filter, mem_crossings]
    tauto
  have h₃ : (∏ α ∈ (C.crossings j k).filter (fun α => α ∉ C.pos i), f α) =
      ∏ α ∈ C.returns i j k, f (-α) := by
    refine Finset.prod_bij' (fun α _ => -α) (fun α _ => -α) ?_ ?_ ?_ ?_ ?_
    · intro α h
      obtain ⟨hjk, hi⟩ := Finset.mem_filter.mp h
      obtain ⟨hj, hk⟩ := (C.mem_crossings j k).mp hjk
      have ha := (C.chamber j).subset hj
      exact (C.mem_returns i j k).mpr
        ⟨⟨((C.chamber i).neg_mem ha).mpr hi, fun h' => ((C.chamber j).neg_mem ha).mp h' hj⟩,
          ((C.chamber k).neg_mem ha).mpr hk⟩
    · intro α h
      obtain ⟨⟨hi, hj⟩, hk⟩ := (C.mem_returns i j k).mp h
      have ha := (C.chamber i).subset hi
      exact Finset.mem_filter.mpr ⟨(C.mem_crossings j k).mpr
        ⟨((C.chamber j).neg_mem ha).mpr hj, fun h' => ((C.chamber k).neg_mem ha).mp h' hk⟩,
        fun h' => ((C.chamber i).neg_mem ha).mp h' hi⟩
    · exact fun α _ => neg_neg α
    · exact fun α _ => neg_neg α
    · exact fun α _ => congrArg f (neg_neg α).symm
  rw [← Finset.prod_filter_mul_prod_filter_not (C.crossings i j) (fun α => α ∈ C.pos k),
    ← Finset.prod_filter_mul_prod_filter_not (C.crossings j k) (fun α => α ∈ C.pos i),
    ← Finset.prod_filter_mul_prod_filter_not (C.crossings i k) (fun α => α ∈ C.pos j),
    h₁, h₂, h₃, Finset.prod_mul_distrib]
  unfold returns
  ac_rfl

end Langlands.RealReductive.RootArrangement.Labeling

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor.Archimedean

namespace WallBlock

def SelfDualScale : WallBlock → Prop
  | .real a c _ _ => (c : ℝ) ^ 2 = |(a : ℝ)|
  | .complex a c _ _ => (c : ℝ) = ‖(a : ℂ)‖

def detMinusOne : WallBlock → ℂˣ
  | .real _ _ _ X => (X.blocks.map fun x => x.determinant (-1)).prod
  | .complex _ _ _ X => (X.blocks.map fun d => d.character (-1)).prod

theorem epsilon_pair {b : WallBlock} (h : b.SelfDualScale) (z : ℂ) :
    b.grade.eps.val (1 / 2 + z) * b.dual.grade.eps.val (1 / 2 + -z) = b.detMinusOne := by
  rw [show (1 : ℂ) / 2 + -z = 1 - (1 / 2 + z) by ring]
  cases b with
  | real a c hc X => exact archimedeanProduct.2.1 X.blocks a c hc h _
  | complex a c hc X => exact archimedeanProduct.1 X.blocks a c hc h _

end WallBlock

namespace WallSpectrum

def SelfDualScales (L : WallSpectrum) : Prop := ∀ x ∈ L.terms, x.2.SelfDualScale

def detMinusOne (L : WallSpectrum) : ℂˣ := (L.terms.map fun x => x.2.detMinusOne).prod

/-- The unit-valued version retains nonvanishing even where the L-factor is singular. -/
def shiftedUnit (L : WallSpectrum) (z : ℂ) : ℂˣ :=
  (L.terms.map fun x => x.2.grade.eps.val (1 / 2 + (x.1.val : ℂ) * z)).prod

theorem coe_shiftedUnit (L : WallSpectrum) (z : ℂ) :
    (L.shiftedUnit z : ℂ) = L.shiftedEpsilon z := by
  obtain ⟨l⟩ := L
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [shiftedUnit, shiftedEpsilon, List.map_cons, List.prod_cons, Units.val_mul] at ih ⊢
    rw [ih]

theorem shiftedUnit_pair {L : WallSpectrum} (h : L.SelfDualScales) (z : ℂ) :
    L.shiftedUnit z * L.dual.shiftedUnit (-z) = L.detMinusOne := by
  obtain ⟨l⟩ := L
  induction l with
  | nil => exact one_mul _
  | cons a l ih =>
    have ha : a.2.SelfDualScale := h a (List.mem_cons_self ..)
    have hl : SelfDualScales ⟨l⟩ := fun x hx => h x (List.mem_cons_of_mem _ hx)
    specialize ih hl
    simp only [shiftedUnit, dual, detMinusOne, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_mul_mul_comm, mul_neg, WallBlock.epsilon_pair ha, ih]

end WallSpectrum
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
