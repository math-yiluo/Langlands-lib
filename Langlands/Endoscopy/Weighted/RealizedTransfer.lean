import Langlands.Endoscopy.Weighted.LocalRealization

/-! # Simultaneous values for the prescribed local families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard Langlands.Ngo.Nonstandard GeometricLie InducedLieDiagram
open scoped NNReal

universe a x y b z t g d u v w

/-- The towers come from the specified diagram with exactly these ordinary
families. Their values use reduction-normalized centralizer measures. -/
def InducedLieDiagram.LocalData.Evaluates {A : BasedDatum.{a,x,y}} {Γ : Type g}
    [Group Γ] [Finite Γ] {r : Γ →* A.datum.Aut} {S : Set A.I}
    {D : InducedLieDiagram.{a,x,y} r S} {E : Frames.{w} D}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} (X : LocalData E π)
    (Z : ∀ p : RegularParameter π r S, RegularLieTower.{u,g,u,u,0,w,u,a,y} p)
    (f : RegularParameter π r S → ℂ) : Prop :=
  (∃ R : Realization.{u,u,u,0,w,u} D π, (∀ i, R.units i = (X.U i).family) ∧ Z = R.atParameter) ∧
  ∀ p, f p = (Z p).reductionValue

/-- Values for arbitrary corresponding measures in each field differ by a
single positive scale on the two sides at a matched pair of parameters. -/
def PairedLieEvaluation.CommonScale {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {k : Type*} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : PairedLieEvaluation M π) (Y : PairedLieEvaluation M π') : Prop :=
  ∀ p q, RegularParameter.Matches P Q p q → ∀ s t s' t',
    (X.first p).MatchedValues M X.units (X.second (X.j p)) s t →
    (Y.first q).MatchedValues M Y.units (Y.second (Y.j q)) s' t' →
    ∃ c : ℝ≥0, 0 < c ∧ s' = (c : ℂ) * s ∧ t' = (c : ℂ) * t

/-- Construct both evaluations from local node data. Only the numerical
comparison and the identity transfer use the individual local theorems. -/
def RealizedTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {D : InducedLieDiagram.{a,x,y} ρ.first M.first} {E : Frames.{w} D}
    {D' : InducedLieDiagram.{b,z,t} ρ.second M.second} {E' : Frames.{w} D'}
    (U : LocalData E π) (V : LocalData E' π) (U' : LocalData E π') (V' : LocalData E' π') : Prop :=
  pairedPrimeBound ψ < ringChar k →
  ∃ (X : PairedLieEvaluation.{u,g,u,u,0,w,u,a,y,u,u,0,w,u,b,t} M π)
    (Y : PairedLieEvaluation.{v,g,v,v,0,w,v,a,y,v,v,0,w,v,b,t} M π'),
    U.Evaluates X.first X.S ∧ V.Evaluates X.second X.T ∧
    U'.Evaluates Y.first Y.S ∧ V'.Evaluates Y.second Y.T ∧ PairedMatching M P Q X.j Y.j ∧
    (WeightedFacetIndependenceStatement.{a,x,y,g,d,u,v,w} →
      WeightedFacetIndependenceStatement.{b,z,t,g,d,u,v,w} →
      OrdinaryKernelStatement.{u} → OrdinaryKernelStatement.{v} →
      ToralIntegralStatement.{u} → ToralIntegralStatement.{v} →
      (∀ p q, RegularParameter.Matches P Q p q → X.S p = Y.S q ∧ X.T (X.j p) = Y.T (Y.j q)) ∧
      PairedLieEvaluation.CommonScale P Q X Y ∧
      (X.IntegralIdentity → PairedRegularIdentity M π' Y.j Y.S Y.T) ∧
      (Y.IntegralIdentity → PairedRegularIdentity M π X.j X.S X.T) ∧
      (PairedRegularIdentity M π X.j X.S X.T ↔ PairedRegularIdentity M π' Y.j Y.S Y.T))

end Langlands.Endoscopy.Weighted
