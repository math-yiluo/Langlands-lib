import Langlands.Endoscopy.Weighted.PairedMatching
import Langlands.Endoscopy.Weighted.RegularLieComparison

/-! # Paired stable transfer from ordinary facet comparisons -/

noncomputable section
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard
open scoped NNReal

namespace Langlands.Endoscopy.Weighted

universe u v w s
universe vA wA iA jA kA sA tA vB wB iB jB kB sB tB

/-- Stable values at all regular parameters for a nonstandard Levi pair.
Each pair of evaluations is required to use corresponding centralizer measures.
No equality of the two values is imposed. -/
structure PairedLieEvaluation {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) where
  units : ToralUnits ψ (SeparableClosure F)
  j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second
  maps : MapsRegularParameters M π units j
  first : ∀ b : RegularParameter π ρ.first M.first,
    RegularLieTower.{u,w,vA,wA,iA,jA,kA,sA,tA} b
  second : ∀ d : RegularParameter π ρ.second M.second,
    RegularLieTower.{u,w,vB,wB,iB,jB,kB,sB,tB} d
  S : RegularParameter π ρ.first M.first → ℂ
  T : RegularParameter π ρ.second M.second → ℂ
  matched : ∀ b, (first b).MatchedValues M units (second (j b)) (S b) (T (j b))

namespace PairedLieEvaluation

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type w} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {k : Type v} [Field k] [Finite k]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}

/-- Geometric support for both stable recursions over this field. -/
def Supported (X : PairedLieEvaluation M π) : Prop :=
  (∀ b, (X.first b).Supported) ∧ ∀ d, (X.second d).Supported

/-- The identity restricted to the integral regular locus. -/
def IntegralIdentity (X : PairedLieEvaluation M π) : Prop :=
  ∀ b : RegularParameter π ρ.first M.first, b.Integral →
    X.S b = (ρ.coefficient M : ℂ) * X.T (X.j b)

/-- Separate ordinary comparisons over the two fields, one for each datum. -/
def OrdinaryComparison (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : PairedLieEvaluation M π) (Y : PairedLieEvaluation M π') : Prop :=
  RegularLieTower.OrdinaryComparison P Q X.first Y.first ∧
  RegularLieTower.OrdinaryComparison P Q X.second Y.second

end PairedLieEvaluation

/-- Change of field for the nonstandard identity. The implications from the
integral identity require support only over the destination field. -/
def PairedTransferStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type v} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : PairedLieEvaluation M π) (Y : PairedLieEvaluation M π') : Prop :=
  pairedPrimeBound ψ < ringChar k →
    PairedMatching M P Q X.j Y.j ∧
    (∀ b c, RegularParameter.Matches P Q b c →
      reductionMass (X.first b).e = reductionMass (X.second (X.j b)).e ∧
      reductionMass (Y.first c).e = reductionMass (Y.second (Y.j c)).e ∧
      reductionMass (X.first b).e = reductionMass (Y.first c).e) ∧
    (PairedLieEvaluation.OrdinaryComparison P Q X Y →
      (∀ b c, RegularParameter.Matches P Q b c → b.Integral →
        ∃ a : ℝ≥0, 0 < a ∧ Y.S c = (a : ℂ) * X.S b ∧
          Y.T (Y.j c) = (a : ℂ) * X.T (X.j b)) ∧
      (X.IntegralIdentity ↔ Y.IntegralIdentity) ∧
      (Y.Supported → X.IntegralIdentity → PairedRegularIdentity M π' Y.j Y.S Y.T) ∧
      (X.Supported → Y.IntegralIdentity → PairedRegularIdentity M π X.j X.S X.T) ∧
      (X.Supported → Y.Supported →
        (PairedRegularIdentity M π X.j X.S X.T ↔ PairedRegularIdentity M π' Y.j Y.S Y.T)))

end Langlands.Endoscopy.Weighted
