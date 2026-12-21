import Langlands.Endoscopy.GenericIntertwining.UnramifiedContinuation
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalBlockValuation
import Langlands.Endoscopy.Classical.TitsEvenFullTopology

/-! # Meromorphic continuation of the same-Levi integrals for the full even orthogonal group

For the full isometry group `O_{2m+2}` over a p-adic field, a standard Levi subgroup `M`
and an irreducible admissible representation `π` of `M`, the same-Levi integrals of the
unramified twists of `π` (block valuation `fullOrthogonalBlockValuation`, residue
cardinality `q_F`) on `P(M)` are realized by a family that is meromorphic in the compact
picture.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits.Even (fullParabolic FullParabolicStatement)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v

/-- `HasUnramifiedContinuation` holds for every irreducible admissible representation `π`
of the standard Levi subgroup `fullM s` of `ClassicalTits.Even.fullPoints m d` (the full
orthogonal group `O_{2m+2}`), for every standard flag `s`, with the twists
`π ⊗ q^{-⟨s, H(·)⟩}` given by `fullOrthogonalBlockValuation hf F s` and the residue
cardinality `q` of `F`. -/
def FullOrthogonalContinuationStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ) (s : EvenOrthogonal.StandardFlag m d) {V : Type v} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (fullParabolic hf F s).M V),
    Langlands.IsAdmissible π → π.IsIrreducible →
    HasUnramifiedContinuation
      (fun s : EvenOrthogonal.StandardFlag m d => fullParabolic hf F s) s π
      (fullOrthogonalBlockValuation hf F s)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)

end Langlands.Endoscopy.GenericIntertwining
