import Langlands.Endoscopy.Nonstandard.UnitTransferAllMeasures
import Langlands.Ngo.Nonstandard.FundamentalLemma

/-! # Ngô's local pairs for the full-Levi Laurent families -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo.Nonstandard
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped _root_.CategoryTheory.MonObj ValuativeRel

attribute [local instance] LocalField.Laurent.valuativeRel
attribute [local instance] LocalPair.field LocalPair.valuation LocalPair.topology
  LocalPair.localField LocalPair.baseField LocalPair.algebra LocalPair.group
  cameral_isAffine cameral_locallyOfFiniteType

/-- Unramified Laurent families with prescribed induced diagrams at the full
Levi pair, whose stable values are, after any choice of centralizer measures,
a common multiple of the two stable Lie integrals of one of Ngô's local pairs
for the same isogeny, at Haar measures that match on the cameral tori. The
pair and the measures may depend on the two measure systems and on the paired
integral regular parameters. -/
def LaurentRealizationStatement : Prop :=
  ∀ {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {Γ : Type} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ), M.first = Set.univ → M.second = Set.univ →
    ∀ (k : Type) [Field k] [Finite k], GoodResidueCharacteristic ψ k →
    ∀ (π : UnramifiedQuotient (LaurentSeries k) Γ) {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
      (A₁ : InducedDiagram (RootInduction.trivial M.levi₁))
      (A₂ : InducedDiagram (RootInduction.trivial M.levi₂))
      (p : ℕ) [Fact p.Prime] [CharP (LaurentSeries k) p],
      ρ.GoodAt p → ¬ p ∣ Nat.card Γ → InvariantFrame ρ.first e →
      ∃ (X : StableLieFamily M.levi₁ π e) (Y : StableLieFamily M.levi₂ π (e.trans (realPush ψ))),
        X.A = A₁ ∧ Y.A = A₂ ∧ X.Unramified ∧ Y.Unramified ∧
        ∀ (mx : X.MeasureSystem) (ny : Y.MeasureSystem)
          (b : IntegralRegularParameter π ρ.first M.first)
          (c : IntegralRegularParameter π ρ.second M.second),
          PairedAt M (X.withMeasures mx) (Y.withMeasures ny) b.val c.val →
          ∃ P : LocalPair.{0,0,0,0,0,0},
            Nat.card P.k = Nat.card k ∧ P.A = A ∧ P.B = B ∧ HEq P.ψ ψ ∧
            letI : TopologicalSpace (rationalPoints P.J.group.toGrp) :=
              rationalPointTopology P.F P.J.group.X
            letI : TopologicalSpace (rationalPoints P.K.group.toGrp) :=
              rationalPointTopology P.F P.K.group.X
            letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
            letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
            ∃ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group)
              (_ : dt.IsHaarMeasure) (_ : du.IsHaarMeasure) (d : ℂ),
              CameralHaar P.ψ P.g P.J P.K dt du ∧
              (X.withMeasures mx).stable b.val = d * P.s.orbital dt ∧
              (Y.withMeasures ny).stable c.val = d * P.t.orbital du

/-- The realization by Ngô's local pairs reduces the full-Levi Laurent identity
to Ngô's Theorem 1.12.7. -/
def NgoFullLeviReductionStatement : Prop :=
  LaurentRealizationStatement → PrescribedDiagrams.AllMeasures.NgoFullLeviStatement

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
