import Langlands.Endoscopy.Weighted.ComparisonFields
import Langlands.Endoscopy.Weighted.PairedSourceModels
import Langlands.Endoscopy.Weighted.EqualCharPairedTransfer

/-! # Paired transfer from Laurent series over the target residue field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GeometricLie
open scoped NNReal

universe a x y b z t g u w
attribute [local instance] LocalField.Laurent.valuativeRel

/-- Start with the target quotient and families. On their two diagrams
choose Laurent series families with simultaneous reduction measures.
Compare the original paired measures by one common positive factor. -/
def PairedLaurentTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (X : StableLieFamily M.levi₁ π e) (Y : StableLieFamily M.levi₂ π (e.trans (realPush ψ))) : Prop :=
  let R := ComparisonFields.laurent π
  letI : Fact (ringChar (LocalField.ResidueField F)).Prime :=
    ⟨(ComparisonFields.laurent_char (LocalField.ResidueField F)).2⟩
  letI : CharP (LaurentSeries (LocalField.ResidueField F)) (ringChar (LocalField.ResidueField F)) :=
    (ComparisonFields.laurent_char (LocalField.ResidueField F)).1 ▸
      (inferInstance : CharP (LaurentSeries (LocalField.ResidueField F))
        (ringChar (LaurentSeries (LocalField.ResidueField F))))
  max (pairedPrimeBound ψ) (Nat.card Γ) < ringChar (LocalField.ResidueField F) →
  LeviDirections ρ.first M.first → X.Unramified → Y.Unramified →
  StableLieFamily.ModelInputs X.A R.other e (ringChar (LocalField.ResidueField F)) →
  StableLieFamily.ModelInputs Y.A R.other (e.trans (realPush ψ)) (ringChar (LocalField.ResidueField F)) →
  WeightedFacetIndependenceStatement.{a,x,y,g,u,u,u,w} →
  WeightedFacetIndependenceStatement.{b,z,t,g,u,u,u,w} →
  OrdinaryKernelStatement.{u} → ToralIntegralStatement.{u} →
  ρ.GoodAt (ringChar (LocalField.ResidueField F)) ∧
  ∃ (U : StableLieFamily M.levi₁ R.other e)
    (W : StableLieFamily M.levi₂ R.other (e.trans (realPush ψ)))
    (m : X.MeasureSystem) (n : Y.MeasureSystem)
    (ht : ParameterUnits ψ (SeparableClosure (LaurentSeries (LocalField.ResidueField F))))
    (ht' : ParameterUnits ψ (SeparableClosure F))
    (j : RegularParameter R.other ρ.first M.first ≃ RegularParameter R.other ρ.second M.second)
    (j' : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second),
    U.A = X.A ∧ W.A = Y.A ∧ U.Unramified ∧ W.Unramified ∧
    MapsRegularParameters M R.other ht.1 j ∧ MapsRegularParameters M π ht'.1 j' ∧
    PairedMatching M R.second R.first j j' ∧
    (∀ p, PairedAt M U W p (j p)) ∧
    (∀ q, PairedAt M (X.withMeasures m) (Y.withMeasures n) q (j' q)) ∧
    (∀ p, U.ReducedAt p) ∧ (∀ r, W.ReducedAt r) ∧
    (∀ q, (X.withMeasures m).ReducedAt q) ∧ (∀ s, (Y.withMeasures n).ReducedAt s) ∧
    (∀ p q, RegularParameter.Matches R.second R.first p q →
      U.stable p = (X.withMeasures m).stable q ∧ W.stable (j p) = (Y.withMeasures n).stable (j' q)) ∧
    (∀ q s, PairedAt M X Y q s → ∃ p, RegularParameter.Matches R.second R.first p q ∧
      RegularParameter.Matches R.second R.first (j p) s ∧
      ∃ c : ℝ≥0, 0 < c ∧ X.stable q = (c : ℂ) * U.stable p ∧ Y.stable s = (c : ℂ) * W.stable (j p)) ∧
    (InvariantFrame ρ.first e → PairedLocalIdentity M U W (ringChar (LocalField.ResidueField F)) →
      PairedRegularIdentity M π j' (X.withMeasures m).stable (Y.withMeasures n).stable ∧
      ∀ q s, PairedAt M X Y q s → X.stable q = (ρ.coefficient M : ℂ) * Y.stable s)

end Langlands.Endoscopy.Weighted
