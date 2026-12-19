import Langlands.Endoscopy.Weighted.PairedLabelling
import Langlands.Endoscopy.Weighted.ParameterPrime
import Langlands.Endoscopy.Weighted.JointAction

/-! # Paired regular labels for fields of equal residue cardinality -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u v w s

/-- The single-datum labelling theorem at all choices of grading and finite quotient. -/
def RealizesRegularLabels {D : BasedDatum} {Γ : Type w} [Group Γ] [Finite Γ]
    (ρ : Γ →* D.datum.Aut) (S : Set D.I) (k : Type v) [Field k] [Finite k]
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Prop :=
  ∀ {C : FieldFrame k F} {E : TameFrame C} (P : TameGrading E) (π : UnramifiedQuotient F Γ)
    (π₀ : Gal(AlgebraicClosure k/k) →* Γ), RegularLabellingStatement P π π₀ ρ S

/-- The field and single-datum inputs with no comparison between the two root data. -/
def LabellingInputs {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (k : Type v) [Field k] [Finite k] (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  TameFrameExistenceStatement.{u,v} ∧ TameGradingStatement.{u,v} ∧
    TameQuotientStatement.{u,v,w} ∧ RealizesRegularLabels ρ.first M.first k F ∧
    RealizesRegularLabels ρ.second M.second k F

/-- Starting from a quotient on `F`, realize the simultaneous label graph
on `F` and `L`, including a compatible quotient on `L`. -/
def PairedLabellingExistenceStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    (k : Type v) [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (π : UnramifiedQuotient F Γ)
    (L : Type s) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (N : ℕ) : Prop :=
  LocalField.residueCardinality F = Nat.card k → LocalField.residueCardinality L = Nat.card k →
  Module.finrank ℤ A.X ≤ N → Module.finrank ℤ B.X ≤ N →
  WaldspurgerGood N (ringChar k) → ¬ringChar k ∣ parameterModulus ψ →
  LabellingInputs M k F → LabellingInputs M k L →
    ∃ (C : FieldFrame k F) (C' : FieldFrame k L) (E : TameFrame C) (E' : TameFrame C')
      (P : TameGrading E) (Q : TameGrading E') (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
      (π' : UnramifiedQuotient L Γ), Function.Surjective π₀ ∧
      IsOpen (π₀.ker : Set Gal(AlgebraicClosure k/k)) ∧ E.MatchesQuotient π.proj π₀ ∧
      E'.MatchesQuotient π'.proj π₀ ∧
      ∃ (hk : ToralUnits ψ (AlgebraicClosure k)) (D : PairedLabelling M π₀ P π)
        (D' : PairedLabelling M π₀ Q π'), PairedLabellingStatement ρ M π₀ hk D D'

end Langlands.Endoscopy.Weighted
