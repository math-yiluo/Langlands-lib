import Langlands.Endoscopy.Weighted.StandardRowComparison
import Langlands.Endoscopy.Weighted.StandardBound
import Langlands.Endoscopy.Weighted.OrdinaryKernelProof
import Langlands.Endoscopy.Weighted.ToralIntegralProof
import Langlands.Endoscopy.Weighted.BarredLieRow

/-! # The standard local input on a barred Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GeometricLie

universe a b i j k r
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LocalField.Laurent.valuativeRel

namespace BarredLieRow
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type} [Group Γ] [Finite Γ]
  {B : BasedDatum.{0,0,0}} {D : EndoscopicLifts (DualTorus B)}
  {π : UnramifiedQuotient F Γ} {P : PlacedInduction B Γ D}
  {R : BarredLieRow.{0,a,b,i,j,k} π P}

/-- Identify the row with the local realization of root induction and
supply the geometric inputs over the Laurent series field. -/
structure LocalModel (R : BarredLieRow.{0,a,b,i,j,k} π P) where
  E : RootInduction R.ρ R.σ R.S R.M
  A : InducedDiagram E
  V : Type r
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  e : V ≃ₗ[ℝ] RealCocharacters P.G.datum
  X : E.LocalData A π e
  charts : StandardDiagram.Realization.Charts R.X X.realization
  ordinary : X.U.Normalized
  induced : ∀ i, (X.Ui i).Normalized
  directions : LeviDirections R.σ R.M
  chamber : E.HasChamber
  frame : InvariantFrame R.σ e
  models : ∀ p : ℕ, ∀ [Fact p.Prime] [CharP (LaurentSeries (LocalField.ResidueField F)) p],
    RootInduction.PositiveModels A (ComparisonFields.laurent π).other e p

namespace LocalModel
attribute [instance] normed inner dim
variable (T : LocalModel.{a,b,i,j,k,r} R)

/-- Exactly the positive characteristic standard equations at this
induction, on the comparison field. -/
def Source : Prop :=
  ∀ Y : T.E.LocalData T.A (ComparisonFields.laurent π).other T.e, ∀ p : ℕ,
    ∀ [Fact p.Prime] [CharP (LaurentSeries (LocalField.ResidueField F)) p],
      StandardLocalIdentity Y p

private theorem ranks (D : BasedDatum.{0,0,0}) : Module.finrank ℤ D.X = Module.finrank ℤ D.Y := by
  classical
  exact (D.datum.toLinearMap.toPerfPair.trans
    (Module.Free.chooseBasis ℤ D.Y).toDualEquiv.symm).finrank_eq

omit [Finite Γ] in
/-- One bound on the barred ambient datum controls every placed group. -/
theorem placed_rank (P : PlacedInduction B Γ D) :
    Module.finrank ℤ P.G.datum.X ≤ Module.finrank ℤ B.X := by
  rw [ranks P.G.datum, ranks B]
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := P.G.placement.characters.toIntLinearMap) P.G.placement.onto

theorem allRegular {N : ℕ} (hN : Module.finrank ℤ B.X ≤ N)
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField F)))
    (hΓ : ¬ ringChar (LocalField.ResidueField F) ∣ Nat.card Γ)
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r}) (hs : T.Source) : R.AllRegular := by
  obtain ⟨hchar, -⟩ := ComparisonFields.laurent_char (LocalField.ResidueField F)
  let : CharP (LaurentSeries (LocalField.ResidueField F)) (ringChar (LocalField.ResidueField F)) := by
    rw [← hchar]
    infer_instance
  have h := T.X.of_positive_models (ComparisonFields.laurent π) H ordinaryKernel ordinaryKernel
    ToralIntegral.toralIntegralStatement T.ordinary T.induced hg ((placed_rank P).trans hN)
    hΓ T.directions T.chamber T.frame T.models hs
  exact fun q => T.charts.equation q ((T.X.equation_iff q).mp (h q))

end LocalModel
end BarredLieRow
end Langlands.Endoscopy.Weighted
