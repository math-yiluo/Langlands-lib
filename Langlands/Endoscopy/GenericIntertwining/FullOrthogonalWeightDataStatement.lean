import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalBlockValuation

/-! # The weight data of the full even orthogonal group

For the full isometry group `O_{2m+2}` of the quadratic form of discriminant `d` over a p-adic
field, read through the frame `Even.fullFrame m d ρ hρ` (both components) with the Levi datum
`Even.fullLevel s ρ` of the standard Levi subgroup `fullM s`, the frame weight data compute
Arthur's normalizing factors (2.3.3): the block characters of
`fullOrthogonalBlockValuation` exist, and the weights of `ρ^∨_{Q'|Q}` split along the
separating root Levi subgroups.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ArthurNormalization
open ClassicalTits.Even (fullFrame fullParabolic FullParabolicStatement)
open EvenOrthogonal (StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField

universe u r

/-- Let `F` be a p-adic field with residue cardinality `q_F`, `d ∈ Fˣ`, `K ⊇ F` a field of
characteristic zero containing a square root `ρ` of `d`, and `s` a standard flag. For the full
orthogonal group `O_{2m+2}` (`ClassicalTits.Even.fullPoints m d`) with its standard parabolic
subgroups `fullParabolic hf F t`, read through `Even.fullFrame m d ρ hρ` with the Levi datum
`Even.fullLevel s ρ`:
* for every uniformizer `ϖ` of `F` there are block characters `wt` with `ExponentsMatch` for
  the block valuation `fullOrthogonalBlockValuation hf F s`, with `q = q_F` and the image of `ϖ`
  in `K`;
* `WeightPartition` holds for the Levi subgroup `fullM s`. -/
def FullOrthogonalWeightDataStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ) (K : Type r) [Field K] [CharZero K] [Algebra F.Carrier K] (ρ : K)
    (hρ : ρ ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d),
    (∀ ϖ : F.Carrierˣ, (PadicField.canonicalTopologicalData F).ord (ϖ : F.Carrier) = 1 →
      ∃ wt, ExponentsMatch (fullFrame m d ρ hρ) (Even.fullLevel s ρ)
        (fullOrthogonalBlockValuation hf F s)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)
        (Units.map (algebraMap F.Carrier K).toMonoidHom ϖ) wt) ∧
    WeightPartition (fun t : StandardFlag m d => fullParabolic hf F t)
      (fullParabolic hf F s).M (fullFrame m d ρ hρ) (Even.fullLevel s ρ)

end Langlands.Endoscopy.GenericIntertwining
