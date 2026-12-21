import Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalBlockValuation
import Langlands.Endoscopy.Classical.TitsEvenFullTopology

/-! # Products of the same-Levi integrals for the full even orthogonal group

For the full isometry group `O_{2m+2}` over a p-adic field, a standard Levi subgroup `M`
and an irreducible admissible representation `π` of `M`, every meromorphic family realizing
the same-Levi integrals of the unramified twists of `π` (block valuation
`fullOrthogonalBlockValuation`, residue cardinality `q_F`) on `P(M)`, for measures compatible
with the chamber distance, satisfies `J_{Q''|Q} = J_{Q''|Q'} J_{Q'|Q}` where the chamber
distance is additive and `J_{Q|Q} = 1`, on a dense open set of parameters (Waldspurger 2003,
IV.1 (12)).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits.Even (fullParabolic FullParabolicStatement)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v

/-- `HasUnramifiedProducts` holds for every irreducible admissible representation `π` of the
standard Levi subgroup `fullM s` of `ClassicalTits.Even.fullPoints m d` (the full orthogonal
group `O_{2m+2}`), for every standard flag `s`, with the twists `π ⊗ q^{-⟨s, H(·)⟩}` given by
`fullOrthogonalBlockValuation hf F s` and the residue cardinality `q` of `F`. -/
def FullOrthogonalProductStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ) (s : EvenOrthogonal.StandardFlag m d) {V : Type v} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (fullParabolic hf F s).M V),
    Langlands.IsAdmissible π → π.IsIrreducible →
    HasUnramifiedProducts
      (fun s : EvenOrthogonal.StandardFlag m d => fullParabolic hf F s) s π
      (fullOrthogonalBlockValuation hf F s)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)

end Langlands.Endoscopy.GenericIntertwining
