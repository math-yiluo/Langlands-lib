import Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts
import Langlands.Endoscopy.GenericIntertwining.BlockValuation

/-! # Products of the same-Levi integrals for the p-adic classical groups

For the matrix models of `Sp_{2n}`, `SO_{2n+1}`, quasi-split `SO_{2m+2}` and quasi-split
unitary groups over a p-adic field, a standard Levi subgroup `M` and an irreducible
admissible representation `π` of `M`, every meromorphic family realizing the same-Levi
integrals of the unramified twists of `π` on `P(M)`, for measures compatible with the
chamber distance, satisfies `J_{Q''|Q} = J_{Q''|Q'} J_{Q'|Q}` where the chamber distance is
additive and `J_{Q|Q} = 1`, on a dense open set of parameters (Waldspurger 2003, IV.1 (12)).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v w

/-- `HasUnramifiedProducts` holds for every irreducible admissible representation `π` of a
standard Levi subgroup of the three families of matrix models, with the twists
`π ⊗ q^{-⟨s, H(·)⟩}` given by the block valuation `H` of the model and the residue
cardinality `q`: `SplitBC.points b n F` (`Sp_{2n}` and `SO_{2n+1}`) with
`splitBCBlockValuation`; `EvenOrthogonal.MatrixModel.points m d` (quasi-split `SO_{2m+2}`)
with `evenOrthogonalBlockValuation`, for the flags `s` whose middle factor is not the split
torus `SO_2` (excluded: no wing, cuts ending at `m`, `d` a square); and
`QuasiSplitUnitary.points F E b n` with `unitaryBlockValuation` and the residue cardinality
of `E`. -/
def ClassicalUnramifiedProductStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ)
      (c : EvenOrthogonal.Cuts n) {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (SplitBC.standardParabolic (b := b) F c).M V),
      Langlands.IsAdmissible π → π.IsIrreducible →
      HasUnramifiedProducts
        (fun c : EvenOrthogonal.Cuts n => SplitBC.standardParabolic (b := b) F c) c π
        (splitBCBlockValuation F b c)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
      (s : EvenOrthogonal.StandardFlag m d) {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (EvenOrthogonal.MatrixModel.standardParabolic F s).M V),
      (s.wing = none → s.cuts.last = m → ¬ IsSquare (d : F.Carrier)) →
      Langlands.IsAdmissible π → π.IsIrreducible →
      HasUnramifiedProducts
        (fun s : EvenOrthogonal.StandardFlag m d =>
          EvenOrthogonal.MatrixModel.standardParabolic F s) s π
        (evenOrthogonalBlockValuation F s)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{w} p)
      [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
      [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ)
      (c : EvenOrthogonal.Cuts n) {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (QuasiSplitUnitary.standardParabolic F E b c).M V),
      Langlands.IsAdmissible π → π.IsIrreducible →
      HasUnramifiedProducts
        (fun c : EvenOrthogonal.Cuts n => QuasiSplitUnitary.standardParabolic F E b c) c π
        (unitaryBlockValuation F E b c)
        ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ))

end Langlands.Endoscopy.GenericIntertwining
