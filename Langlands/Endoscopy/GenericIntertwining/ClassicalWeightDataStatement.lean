import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.Endoscopy.Classical.TitsSplitBC
import Langlands.Endoscopy.Classical.TitsEven
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # The weight data of the p-adic classical groups

For the matrix models of `Sp_{2n}`, `SO_{2n+1}`, quasi-split `SO_{2m+2}` and quasi-split
unitary groups, read through their Tits frames, the frame weight data compute Arthur's
normalizing factors (2.3.3) on the standard Levi subgroups. The block characters of the
published block valuations exist, and the weights of `ρ^∨_{Q'|Q}` split along the separating
root Levi subgroups.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ArthurNormalization
open EvenOrthogonal (Cuts StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v r

/-- Let `F` be a p-adic field with residue cardinality `q_F`.
* For `Sp_{2n}` or `SO_{2n+1}` (`SplitBC.points b n F`) and a cut `c`, read through the frame
  `BC.frame F b n` with the Levi datum `BC.level b c` of the standard Levi subgroup `M` of `c`:
  for every uniformizer `ϖ` of `F` there are block characters `wt` with
  `ExponentsMatch` for the block valuation `splitBCBlockValuation F b c` with `q = q_F`, and
  `WeightPartition` holds for `M`.
* For quasi-split `SO_{2m+2}` (`EvenOrthogonal.MatrixModel.points m d`) and a standard flag `s`,
  read through `Even.frame m d ρ hρ` over a field `K ⊇ F` of characteristic zero containing a
  square root `ρ` of `d`, with the Levi datum `Even.level s ρ`: the same, for
  `evenOrthogonalBlockValuation F s` with `q = q_F` and the image of `ϖ` in `K`.
* For the quasi-split unitary group `QuasiSplitUnitary.points F E b n` of a quadratic
  extension `E/F` and a cut `c`, read through `Unitary.frame F E b n` with the Levi datum
  `Unitary.level b c`: the same, for `unitaryBlockValuation F E b c` with `q = q_E` (the
  residue cardinality of `E`) and the image of `ϖ` in `E`. -/
def ClassicalWeightDataStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ) (c : Cuts n),
    (∀ ϖ : F.Carrierˣ, (PadicField.canonicalTopologicalData F).ord (ϖ : F.Carrier) = 1 →
      ∃ wt, ExponentsMatch (BC.frame F b n) (BC.level b c) (splitBCBlockValuation F b c)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) ϖ wt) ∧
    WeightPartition (fun d : Cuts n => SplitBC.standardParabolic (b := b) F d)
      (SplitBC.standardParabolic (b := b) F c).M (BC.frame F b n) (BC.level b c)) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (K : Type r) [Field K] [CharZero K] [Algebra F.Carrier K] (ρ : K)
    (hρ : ρ ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d),
    (∀ ϖ : F.Carrierˣ, (PadicField.canonicalTopologicalData F).ord (ϖ : F.Carrier) = 1 →
      ∃ wt, ExponentsMatch (Even.frame m d ρ hρ) (Even.level s ρ)
        (evenOrthogonalBlockValuation F s)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)
        (Units.map (algebraMap F.Carrier K).toMonoidHom ϖ) wt) ∧
    WeightPartition (fun t : StandardFlag m d => EvenOrthogonal.MatrixModel.standardParabolic F t)
      (EvenOrthogonal.MatrixModel.standardParabolic F s).M (Even.frame m d ρ hρ)
      (Even.level s ρ)) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ) (c : Cuts n),
    (∀ ϖ : F.Carrierˣ, (PadicField.canonicalTopologicalData F).ord (ϖ : F.Carrier) = 1 →
      ∃ wt, ExponentsMatch (Unitary.frame F E b n) (Unitary.level b c)
        (unitaryBlockValuation F E b c)
        ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)
        (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom ϖ) wt) ∧
    WeightPartition (fun d : Cuts n => QuasiSplitUnitary.standardParabolic F E b d)
      (QuasiSplitUnitary.standardParabolic F E b c).M (Unitary.frame F E b n) (Unitary.level b c))

end Langlands.Endoscopy.GenericIntertwining
