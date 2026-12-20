import Langlands.Endoscopy.Weighted.InducedLieTower
import Langlands.Endoscopy.Weighted.PairedTransfer
import Langlands.Endoscopy.Weighted.WeightedFacetIndependence

/-! # Simultaneous transfer from the individual local facet calculation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped NNReal

universe a x y b z t g d u v w

/-- Each induced term is a local Lie family, with the same real frame over
the two fields. The two towers use the same based subsystems and restrictions. -/
def LocalInducedModels {A : BasedDatum.{a,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (X : ∀ p : RegularParameter π r S, RegularLieTower.{u,g,u,u,0,w,u,a,y} p)
    (Y : ∀ q : RegularParameter π' r S, RegularLieTower.{v,g,v,v,0,w,v,a,y} q) : Prop :=
  ∃ (D : InducedLieDiagram.{a,x,y} r S)
    (R : InducedLieDiagram.Realization.{u,u,u,0,w,u} D π)
    (R' : InducedLieDiagram.Realization.{v,v,v,0,w,v} D π'),
    X = R.atParameter ∧ Y = R'.atParameter ∧
    ∀ i, ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (e : V ≃ₗ[ℝ] RealCocharacters (D.H i))
      (C : LocalLevi π (D.action i) (D.T i)) (C' : LocalLevi π' (D.action i) (D.T i))
      (U : LocalLieFamily C e) (U' : LocalLieFamily C' e),
      R.units i = U.family ∧ R'.units i = U'.family ∧ U.Integral ∧ U'.Integral ∧
      IsQuasiSplit C.M ∧ IsQuasiSplit C'.M ∧
      WeylUnitCentralizerStatement _ C.P.toSplitPinning ∧
      WeylUnitCentralizerStatement _ C'.P.toSplitPinning

/-- Transfer from the local comparison of a single ordinary class at the
hyperspecial facet, with separate support and class parametrization inputs. -/
def LocalPairedTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : PairedLieEvaluation.{u,g,u,u,0,w,u,a,y,u,u,0,w,u,b,t} M π)
    (Y : PairedLieEvaluation.{v,g,v,v,0,w,v,a,y,v,v,0,w,v,b,t} M π') : Prop :=
  pairedPrimeBound ψ < ringChar k →
  LocalInducedModels X.first Y.first → LocalInducedModels X.second Y.second →
  WeightedFacetIndependenceStatement.{a,x,y,g,d,u,v,w} →
  WeightedFacetIndependenceStatement.{b,z,t,g,d,u,v,w} →
  OrdinaryKernelStatement.{u} → OrdinaryKernelStatement.{v} →
  ToralIntegralStatement.{u} → ToralIntegralStatement.{v} →
  PairedMatching M P Q X.j Y.j ∧
  PairedLieEvaluation.OrdinaryComparison P Q X Y ∧ X.Supported ∧ Y.Supported ∧
  (∀ p q, RegularParameter.Matches P Q p q → p.Integral →
    ∃ c : ℝ≥0, 0 < c ∧ Y.S q = (c : ℂ) * X.S p ∧
      Y.T (Y.j q) = (c : ℂ) * X.T (X.j p)) ∧
  (X.IntegralIdentity → PairedRegularIdentity M π' Y.j Y.S Y.T) ∧
  (Y.IntegralIdentity → PairedRegularIdentity M π X.j X.S X.T) ∧
  (PairedRegularIdentity M π X.j X.S X.T ↔ PairedRegularIdentity M π' Y.j Y.S Y.T)

end Langlands.Endoscopy.Weighted
