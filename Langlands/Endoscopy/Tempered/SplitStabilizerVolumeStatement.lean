import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.Endoscopy.Tempered.OrbitCellStatement
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Volume of an exponential lattice in the stabilizer of a split regular nilpotent -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Topology
open Filter MeasureTheory NormedSpace MulAction Tempered

/-- A two-sided Haar normalization on the stabilizer of a principal element
makes the intersection volumes equal to the `n`th powers of the moduli. -/
def SplitStabilizerVolumeStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ) (c : Fin n → F),
    (∀ i, c i ≠ 0) →
    let G := points b n F
    letI := adjointAction b n F
    ∀ Y : lieSpace b n F, Y.val = ∑ i : Fin n, c i • negativeSimple b F i →
    let H := stabilizer G Y
    ∀ [MeasurableSpace H] [BorelSpace H] (e : OpenPartialHomeomorph (lieSpace b n F) G)
      (L : AddSubgroup (lieSpace b n F)), 0 ∈ e.source → e 0 = 1 →
      (∀ m ∈ e.source, (e m).val.val = exp m.val) →
      IsOpen (L : Set (lieSpace b n F)) → IsCompact (L : Set (lieSpace b n F)) →
      ∃ (dh : Measure H) (_ : dh.IsHaarMeasure) (_ : dh.IsMulRightInvariant),
        ∀ t : ℕ → Fˣ, Tendsto (fun j => (t j : F)) atTop (𝓝 0) →
        ∀ᶠ j in atTop,
          (dh.real {h : H | (h : G) ∈ e '' (scaledSubgroup L (t j) : Set (lieSpace b n F))} : ℂ) =
            dilationRadius (t j) ^ n

end Langlands.Endoscopy.SplitBC
