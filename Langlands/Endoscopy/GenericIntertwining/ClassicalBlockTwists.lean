import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.Classical.TitsEvenFull
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # Signed block cocharacters detecting the restricted coroots -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (cells)
open SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Classical

universe u v

/-- Signed indicator cocharacters for the diagonal blocks belong to the split
center and detect every nonzero restricted coroot. For the full orthogonal
group use the labels and level of the stable flag. -/
def ClassicalBlockTwistsStatement : Prop :=
  let detects := fun {k : Kind} {n N : ℕ} (L : Levi k n) (a : Lattice n) (lab : Fin N → ℤ) =>
    ∃ wt : Fin (shape lab).length → Lattice n,
      (∀ x i, wt ((shape lab).coordinateBlock x) i =
        (if a i = -lab x then 1 else 0) - (if a i = lab x then 1 else 0)) ∧
      (∀ i, wt i ∈ L.splitCenter) ∧
      (∀ β ∈ (coroots k n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
  (∀ (b : SplitBC.Family) {n : ℕ} (c : Cuts n),
    detects (BC.level b c) (BC.level b c).level (SplitBC.cutLabel b c)) ∧
  (∀ (b : SplitBC.Family) {n : ℕ} (c : Cuts n),
    detects (Unitary.level b c) (Unitary.level b c).level (SplitBC.cutLabel b c)) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
    (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (ρ : K)
    (_hρ : ρ ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d),
    detects (Even.level s ρ) (Even.level s ρ).level (SplitBC.cutLabel .sp (cells s)) ∧
    detects (Even.fullLevel s ρ) (Even.level (Even.stableFlag s) ρ).level
      (SplitBC.cutLabel .sp (cells (Even.stableFlag s))))

end Langlands.Endoscopy.GenericIntertwining
