import Langlands.Group.GL.BlockUnipotentCoordinates
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Entry product measures in block radical coordinates

Grouping scalar entries into rectangular blocks preserves the product measure.
This identifies the entry measures on partial sets of upper blocks with the
block measures used in the complementary multiplication formula. -/

noncomputable section

open MeasureTheory Measure Set

namespace Langlands.GeneralLinear.BlockShape

universe u

variable {n : ℕ} (B : BlockShape n) (R : Type u)

/-- Scalar positions in the upper blocks selected by `P`. -/
abbrev RadicalPatternEntries (P : B.UpperPair → Prop) :=
  Σ ij : Subtype P, Fin (B.size ij.val.1.1) × Fin (B.size ij.val.1.2)

variable [MeasurableSpace R]

/-- The product measure, over rows and columns, on the rectangular block `ij`. -/
def radicalBlockEntryMeasure (μ : Measure R) (ij : B.UpperPair) :
    Measure (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R) :=
  Measure.pi fun _ : Fin (B.size ij.val.1) =>
    Measure.pi fun _ : Fin (B.size ij.val.2) => μ

instance (μ : Measure R) [SigmaFinite μ] (ij : B.UpperPair) :
    SigmaFinite (B.radicalBlockEntryMeasure R μ ij) :=
  inferInstanceAs (SigmaFinite
    (Measure.pi fun _ : Fin (B.size ij.val.1) =>
      Measure.pi fun _ : Fin (B.size ij.val.2) => μ))

/-- Group scalar coordinates first by block and then by row and column. -/
def radicalPatternCurry (P : B.UpperPair → Prop) :
    (B.RadicalPatternEntries P → R) ≃ᵐ
      ((ij : Subtype P) → Matrix (Fin (B.size ij.val.1.1)) (Fin (B.size ij.val.1.2)) R) where
  toEquiv := (Equiv.piCurry fun _ _ => R).trans
    (Equiv.piCongrRight fun ij => Equiv.curry (Fin (B.size ij.val.1.1))
      (Fin (B.size ij.val.1.2)) R)
  measurable_toFun := measurable_pi_iff.mpr fun ij => Matrix.measurable_iff.mpr fun a b =>
    measurable_pi_apply (X := fun _ : B.RadicalPatternEntries P => R) ⟨ij, (a, b)⟩
  measurable_invFun := measurable_pi_iff.mpr fun q =>
    Matrix.measurable_apply.comp (measurable_pi_apply q.1)

@[simp]
theorem radicalPatternCurry_apply (P : B.UpperPair → Prop)
    (x : B.RadicalPatternEntries P → R) (ij : Subtype P)
    (a : Fin (B.size ij.val.1.1)) (b : Fin (B.size ij.val.1.2)) :
    B.radicalPatternCurry R P x ij a b = x ⟨ij, (a, b)⟩ := rfl

/-- Grouping the scalar entries of a partial pattern into blocks preserves the product measure. -/
theorem measurePreserving_radicalPatternCurry (P : B.UpperPair → Prop) [DecidablePred P]
    (μ : Measure R) [SigmaFinite μ] :
    MeasurePreserving (B.radicalPatternCurry R P)
      (Measure.pi fun _ : B.RadicalPatternEntries P => μ)
      (Measure.pi fun ij : Subtype P => B.radicalBlockEntryMeasure R μ ij.val) := by
  let e := B.radicalPatternCurry R P
  have h : MeasurePreserving e.symm
      (Measure.pi fun ij : Subtype P => B.radicalBlockEntryMeasure R μ ij.val)
      (Measure.pi fun _ : B.RadicalPatternEntries P => μ) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq ?_).symm⟩
    intro s hs
    have hpre : e.symm ⁻¹' (univ.pi s) =
        univ.pi (fun ij => univ.pi fun a => univ.pi fun b => s ⟨ij, (a, b)⟩) := by
      ext X
      change e.symm X ∈ univ.pi s ↔ (fun (ij : Subtype P) a b => X ij a b) ∈
        univ.pi (fun ij => univ.pi fun a => univ.pi fun b => s ⟨ij, (a, b)⟩)
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      change (∀ q : B.RadicalPatternEntries P, X q.1 q.2.1 q.2.2 ∈ s q) ↔
        ∀ ij a b, X ij a b ∈ s ⟨ij, (a, b)⟩
      exact ⟨fun h ij a b => h ⟨ij, (a, b)⟩, fun h q => h q.1 q.2.1 q.2.2⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi countable_univ fun q _ => hs q), hpre]
    change (Measure.pi fun ij : Subtype P =>
      Measure.pi fun _ : Fin (B.size ij.val.1.1) =>
        Measure.pi fun _ : Fin (B.size ij.val.1.2) => μ)
      (univ.pi (fun ij => univ.pi fun a => univ.pi fun b => s ⟨ij, (a, b)⟩)) = _
    simp only [Measure.pi_pi, Fintype.prod_sigma, Fintype.prod_prod_type]
  exact h.symm e.symm

section Haar

variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [SecondCountableTopology R]
  [LocallyCompactSpace R] [BorelSpace R]

/-- The product of additive scalar Haar measures is additive Haar on each block. -/
instance (μ : Measure R) [μ.IsAddHaarMeasure] (ij : B.UpperPair) :
    (B.radicalBlockEntryMeasure R μ ij).IsAddHaarMeasure := by
  let : MeasurableAdd₂ R := ⟨continuous_add.measurable⟩
  let : SigmaFinite μ := inferInstance
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin (B.size ij.val.1) =>
    Measure.pi fun _ : Fin (B.size ij.val.2) => μ)

end Haar

end Langlands.GeneralLinear.BlockShape
