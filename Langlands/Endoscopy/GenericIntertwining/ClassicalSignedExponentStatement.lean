import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalBlockValuation
import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # Signed block weights and determinant valuations -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ArthurNormalization SelfDualBlocks
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (cells)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

/-- For every uniformizer, the signed indicator vectors of the blocks, if in the
split center, give the unramified exponents for the block determinant valuations.
The full orthogonal group uses the stable flag to read the signed indicators. -/
def ClassicalSignedExponentStatement : Prop :=
  let signed := fun {n N : ℕ} (a : Lattice n) (lab : Fin N → ℤ)
      (wt : Fin (shape lab).length → Lattice n) =>
    ∀ j i, wt ((shape lab).coordinateBlock j) i =
      (if a i = -lab j then 1 else 0) - (if a i = lab j then 1 else 0)
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) {n : ℕ}
      (c : Cuts n) (t : F.Carrierˣ), F.canonicalTopologicalData.ord (t : F.Carrier) = 1 →
    ∀ wt, signed (BC.level b c).level (SplitBC.cutLabel b c) wt →
      (∀ i, wt i ∈ (BC.level b c).splitCenter) →
      ExponentsMatch (BC.frame F b n) (BC.level b c) (splitBCBlockValuation F b c)
        (F.canonicalTopologicalData.residueCardinality : ℝ)
        (F.canonicalTopologicalData.residueCardinality : ℝ) t wt) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
      [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
      [IsScalarTower (Padic p) F.Carrier E.Carrier]
      (b : SplitBC.Family) {n : ℕ} (c : Cuts n) (t : F.Carrierˣ),
    F.canonicalTopologicalData.ord (t : F.Carrier) = 1 →
    ∀ wt, signed (Unitary.level b c).level (SplitBC.cutLabel b c) wt →
      (∀ i, wt i ∈ (Unitary.level b c).splitCenter) →
      ExponentsMatch (Unitary.frame F E b n) (Unitary.level b c) (unitaryBlockValuation F E b c)
        (E.canonicalTopologicalData.residueCardinality : ℝ)
        (F.canonicalTopologicalData.residueCardinality : ℝ)
        (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom t) wt) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
      {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K] {r : K}
      (hr : r ^ 2 = algebraMap F.Carrier K d.val) (s : StandardFlag m d) (t : F.Carrierˣ),
    F.canonicalTopologicalData.ord (t : F.Carrier) = 1 →
    ∀ wt, signed (Even.level s r).level (SplitBC.cutLabel .sp (cells s)) wt →
      (∀ i, wt i ∈ (Even.level s r).splitCenter) →
      ExponentsMatch (Even.frame m d r hr) (Even.level s r) (evenOrthogonalBlockValuation F s)
        (F.canonicalTopologicalData.residueCardinality : ℝ)
        (F.canonicalTopologicalData.residueCardinality : ℝ)
        (Units.map (algebraMap F.Carrier K).toMonoidHom t) wt) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
      {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K] {r : K}
      (hf : Even.FullParabolicStatement.{u}) (hr : r ^ 2 = algebraMap F.Carrier K d.val)
      (s : StandardFlag m d) (t : F.Carrierˣ),
    F.canonicalTopologicalData.ord (t : F.Carrier) = 1 →
    ∀ wt, signed (Even.level (Even.stableFlag s) r).level
        (SplitBC.cutLabel .sp (cells (Even.stableFlag s))) wt →
      (∀ i, wt i ∈ (Even.fullLevel s r).splitCenter) →
      ExponentsMatch (Even.fullFrame m d r hr) (Even.fullLevel s r)
        (fullOrthogonalBlockValuation hf F s)
        (F.canonicalTopologicalData.residueCardinality : ℝ)
        (F.canonicalTopologicalData.residueCardinality : ℝ)
        (Units.map (algebraMap F.Carrier K).toMonoidHom t) wt)

end Langlands.Endoscopy.GenericIntertwining
