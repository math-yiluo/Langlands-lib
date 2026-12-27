import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGallery

/-! # Cancellation of the spectral ratios by transport of the positive directions -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive
open scoped NNReal

namespace Langlands.RealReductive.RootArrangement.Labeling

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {Φ : RootArrangement W}
  {ι : Type*} (C : Φ.Labeling ι) (i j : ι)

def positives : Finset W := (C.chamber i).finite.toFinset

theorem mem_positives {α : W} : α ∈ C.positives i ↔ α ∈ C.pos i := Set.Finite.mem_toFinset _

theorem neg_crossing {α : W} (h : α ∈ C.crossings i j) : -α ∈ C.crossings j i := by
  obtain ⟨hi,hj⟩ := (C.mem_crossings i j).mp h
  have ha := (C.chamber i).subset hi
  exact (C.mem_crossings j i).mpr ⟨((C.chamber j).neg_mem ha).mpr hj,
    fun hn => ((C.chamber i).neg_mem ha).mp hn hi⟩

/-- Interchanging the chambers negates exactly the lost directions. -/
theorem prod_crossing_ratios {M : Type*} [CommGroup M] (f : W → M) :
    (∏ α ∈ C.crossings i j, f α / f (-α)) =
      (∏ α ∈ C.positives i, f α) / ∏ α ∈ C.positives j, f α := by
  classical
  have he : (∏ α ∈ C.crossings i j, f (-α)) = ∏ α ∈ C.crossings j i, f α := by
    refine Finset.prod_bij' (fun α _ => -α) (fun α _ => -α) ?_ ?_ ?_ ?_ ?_
    · exact fun _ => C.neg_crossing i j
    · exact fun _ => C.neg_crossing j i
    · exact fun α _ => neg_neg α
    · exact fun α _ => neg_neg α
    · exact fun _ _ => rfl
  have hs (l n : ι) : C.crossings l n = C.positives l \ C.positives n := by
    ext α
    rw [mem_crossings, Finset.mem_sdiff, mem_positives, mem_positives]
  rw [Finset.prod_div_distrib, he, hs, hs, Finset.prod_sdiff_div_prod_sdiff]

/-- A weight-preserving bijection of the two positive systems suffices for cancellation. -/
theorem prod_crossing_ratios_eq_one {M : Type*} [CommGroup M] (f : W → M) {e : W → W}
    (hb : Set.BijOn e (C.pos i) (C.pos j)) (hf : ∀ α ∈ C.pos i, f (e α) = f α) :
    (∏ α ∈ C.crossings i j, f α / f (-α)) = 1 := by
  rw [C.prod_crossing_ratios, div_eq_one]
  apply Finset.prod_bij (fun α _ => e α)
  · exact fun _ h => (C.mem_positives j).mpr (hb.mapsTo ((C.mem_positives i).mp h))
  · exact fun _ h _ k => hb.injOn ((C.mem_positives i).mp h) ((C.mem_positives i).mp k)
  · intro β h
    obtain ⟨α, hα, he⟩ := hb.surjOn ((C.mem_positives j).mp h)
    exact ⟨α, (C.mem_positives i).mpr hα, he⟩
  · exact fun α h => (hf α ((C.mem_positives i).mp h)).symm

end Langlands.RealReductive.RootArrangement.Labeling

namespace Langlands.Endoscopy.GenericIntertwining

open ArchimedeanFactors

namespace ArchimedeanFactors.WallSpectrum

/-- Product of reciprocal L-factors at one plus the graded argument. -/
def plus (L : WallSpectrum) (z : ℂ) : ℂ :=
  (L.terms.map fun x => x.2.grade.L.L.denominator (1 + (x.1.val : ℂ) * z)).prod

theorem plus_ne_zero (L : WallSpectrum) {z : ℂ} (hz : z.re = 0) : L.plus z ≠ 0 := by
  obtain ⟨l⟩ := L
  induction l with
  | nil => exact one_ne_zero
  | cons x l ih =>
    simp only [plus, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_ne_zero (x.2.regular (by simp [Complex.mul_re, hz])) ih

theorem ratioAt_eq (L : WallSpectrum) (z : ℂ) : L.ratioAt z = L.plus z / L.dual.plus (-z) := by
  have h (b : WallBlock) : b.dual.grade.L = b.grade.dual := by cases b <;> rfl
  obtain ⟨l⟩ := L
  induction l with
  | nil => simp [ratioAt, plus, dual]
  | cons x l ih =>
    simp only [ratioAt, plus, dual, List.map_cons, List.prod_cons, GradedFactor.ratioAt,
      h, mul_neg, ← sub_eq_add_neg] at ih ⊢
    rw [ih, div_mul_div_comm]

end ArchimedeanFactors.WallSpectrum

namespace SmoothModel.RootSpectrum

open WeylLift WeylLift.CompactLabel

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} (D : RootSpectrum S) {t : S.ComplexDual}
  (k : Module.Dual ℝ S.splitPart → ℂˣ) (q : Module.Dual ℝ S.splitPart → ℝ≥0)
  (i j : CompactLabel S)

def plusUnit (ht : ∀ X, (t X).re = 0) (α : Module.Dual ℝ S.splitPart) : ℂˣ :=
  Units.mk0 ((D.blocks α).plus (t (D.axis α))) ((D.blocks α).plus_ne_zero (ht _))

/-- Stability of the reciprocal L-values on positive directions at one parameter. -/
def StableAt (t : S.ComplexDual) : Prop :=
  ∃ e, Set.BijOn e ((labeling S).pos i) ((labeling S).pos j) ∧
    ∀ α ∈ (labeling S).pos i,
      (D.blocks (e α)).plus (t (D.axis (e α))) = (D.blocks α).plus (t (D.axis α))

theorem ratioAt_root (ht : ∀ X, (t X).re = 0) {α : Module.Dual ℝ S.splitPart}
    (hα : α ∈ S.rootDirections.roots) :
    (D.blocks α).ratioAt (t (D.axis α)) = (↑(D.plusUnit ht α / D.plusUnit ht (-α)) : ℂ) := by
  rw [Units.val_div_eq_div_val, WallSpectrum.ratioAt_eq]
  change _ = (D.blocks α).plus (t (D.axis α)) / (D.blocks (-α)).plus (t (D.axis (-α)))
  rw [D.blocks_neg α hα, D.axis_neg α hα, map_neg]

/-- The spectral part is a quotient of products over all positive directions. -/
theorem splitWeight_prod (ht : ∀ X, (t X).re = 0) :
    (∏ α ∈ (labeling S).crossings i j, D.splitWeight k q t α) =
      (↑((∏ α ∈ (labeling S).positives i, D.plusUnit ht α) /
        ∏ α ∈ (labeling S).positives j, D.plusUnit ht α) : ℂ) *
      ∏ α ∈ (labeling S).crossings i j, (((q α : ℝ) : ℂ) / (k α : ℂ)) := by
  simp only [splitWeight, Finset.prod_mul_distrib]
  rw [← (labeling S).prod_crossing_ratios i j]
  congr 1
  refine Eq.trans ?_ (map_prod (Units.coeHom ℂ) (fun α => D.plusUnit ht α / D.plusUnit ht (-α))
    ((labeling S).crossings i j)).symm
  apply Finset.prod_congr rfl
  intro α hα
  exact D.ratioAt_root ht (((labeling S).chamber i).subset (((labeling S).mem_crossings i j).mp hα).1)

variable {D i j}

theorem StableAt.splitWeight_prod (hs : D.StableAt i j t) (ht : ∀ X, (t X).re = 0) :
    (∏ α ∈ (labeling S).crossings i j, D.splitWeight k q t α) =
      ∏ α ∈ (labeling S).crossings i j, (((q α : ℝ) : ℂ) / (k α : ℂ)) := by
  obtain ⟨e, hb, he⟩ := hs
  have hc := (labeling S).prod_crossing_ratios_eq_one i j (D.plusUnit ht) hb
    (fun α hα => Units.ext (he α hα))
  rw [D.splitWeight_prod k q i j ht, ← (labeling S).prod_crossing_ratios i j, hc,
    Units.val_one, one_mul]

end SmoothModel.RootSpectrum
end Langlands.Endoscopy.GenericIntertwining
