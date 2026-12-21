import Langlands.Endoscopy.GenericIntertwining.SignedVolumes
import Langlands.HarmonicAnalysis.Basic
import Langlands.HarmonicAnalysis.TriangularTranslationProof

/-! # Scalar Haar coordinates on triangular root groups -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis ClassicalTable

universe u v

/-- Scalar coordinates for each block root, with a common additive Haar measure
and a compact open test set in every coordinate. -/
structure RootEntries (m : ℕ) (k : Type u) [AddCommGroup k] [TopologicalSpace k]
    [MeasurableSpace k] where
  scalar : AdditiveHaarMeasure k
  count : Root m → ℕ
  test : ∀ r : Root m, Fin (count r) → Set k
  compact : ∀ r j, IsCompact (test r j)
  isOpen : ∀ r j, IsOpen (test r j)
  nonempty : ∀ r j, (test r j).Nonempty

namespace RootEntries

variable {m : ℕ} {k : Type u} [AddCommGroup k] [TopologicalSpace k] [MeasurableSpace k]
    (C : RootEntries m k) (I : Finset (Root m))

/-- Individual scalar positions, keeping track of the root label. -/
abbrev Slot := Σ r : I, Fin (C.count r)

/-- Product of the scalar measures in all positions. -/
def volume : Measure (C.Slot I → k) := Measure.pi fun _ => C.scalar.measure

variable [IsTopologicalAddGroup k] [BorelSpace k] [SecondCountableTopology k]
    [LocallyCompactSpace k]

/-- Group the scalar coordinates into one finite product per root. -/
def boxes : RootBoxes m where
  space r := Fin (C.count r) → k
  measure r := Measure.pi fun _ => C.scalar.measure
  box r := Set.univ.pi (C.test r)
  measurableSet r := MeasurableSet.pi Set.countable_univ fun j _ => (C.isOpen r j).measurableSet
  positive r := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      ((C.isOpen r j).measure_pos C.scalar.measure (C.nonempty r j)).ne'
  finite r := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun j _ => (C.compact r j).measure_lt_top.ne

def flatten : (∀ r : I, Fin (C.count r) → k) ≃ᵐ (C.Slot I → k) :=
  (MeasurableEquiv.piCurry (fun (r : I) (_ : Fin (C.count r)) => k)).symm

theorem flatten_preserving :
    MeasurePreserving (C.flatten I) (Measure.pi fun r : I => C.boxes.measure r) (C.volume I) := by
  refine ⟨(C.flatten I).measurable, (Measure.pi_eq ?_).symm⟩
  intro s _
  have h : C.flatten I ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun r : I => Set.univ.pi fun j => s ⟨r,j⟩) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h r j => h ⟨r,j⟩, fun h p => h p.1 p.2⟩
  rw [MeasurableEquiv.map_apply, h]
  simp only [boxes, Measure.pi_pi, Fintype.prod_sigma]

variable (A : Type v) [Group A] [TopologicalSpace A]

/-- The increments in left multiplication depend only on lower ranked entries. -/
structure Triangular where
  param : (C.Slot I → k) ≃ₜ A
  rank : C.Slot I → ℕ
  lower : ∀ a : A, ∀ i : C.Slot I, ∀ x y : C.Slot I → k,
    (∀ j, rank j < rank i → x j = y j) →
      param.symm (a * param x) i - x i = param.symm (a * param y) i - y i

namespace Triangular

variable {C I A} (e : C.Triangular I A) [IsTopologicalGroup A]

/-- The raw product of the entry measures is invariant under group translations. -/
theorem preserves (a : A) : MeasurePreserving (fun x => e.param.symm (a * e.param x))
    (C.volume I) (C.volume I) := by
  let f := fun x => e.param.symm (a * e.param x) - x
  have hf : Continuous f :=
    (e.param.symm.continuous.comp (continuous_const.mul e.param.continuous)).sub continuous_id
  have hp := finiteTriangularTranslation (C.Slot I) (fun _ => k) (fun _ => C.scalar.measure)
    e.rank f hf.measurable (e.lower a)
  simpa only [volume, f, Pi.sub_apply, sub_add_cancel] using hp

variable [MeasurableSpace A] [BorelSpace A]

/-- Push the product forward with no rescaling. -/
def measure : Measure A := (C.volume I).map e.param

theorem haar : e.measure.IsHaarMeasure := by
  let _ : IsFiniteMeasureOnCompacts (C.volume I) := by unfold volume; infer_instance
  let _ : IsOpenPosMeasure (C.volume I) := by unfold volume; infer_instance
  have : IsFiniteMeasureOnCompacts e.measure := IsFiniteMeasureOnCompacts.map _ e.param
  have : IsOpenPosMeasure e.measure := e.param.continuous.isOpenPosMeasure_map e.param.surjective
  refine { map_mul_left_eq_self := fun a => ?_ }
  have hp := e.preserves a
  have hm : Measurable (fun x : A => a * x) := (continuous_const.mul continuous_id).measurable
  unfold measure
  rw [Measure.map_map hm e.param.measurable]
  have he : (fun x : A => a * x) ∘ e.param =
      e.param ∘ (fun x => e.param.symm (a * e.param x)) := by
    ext x
    simp
  rw [he, ← Measure.map_map e.param.measurable hp.measurable, hp.map_eq]

omit [IsTopologicalGroup A] in
theorem grouped : MeasurePreserving (e.param ∘ C.flatten I)
    (Measure.pi fun r : I => C.boxes.measure r) e.measure :=
  (MeasurePreserving.mk e.param.measurable rfl).comp (C.flatten_preserving I)

end Triangular
end RootEntries
end Langlands.Endoscopy.GenericIntertwining
