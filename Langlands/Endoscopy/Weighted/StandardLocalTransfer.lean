import Langlands.Endoscopy.Weighted.LocalComparison
import Langlands.Endoscopy.Weighted.ComparisonFields

/-! # Transfer through a diagram of local Lie families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.StandardDiagram

open Nonstandard GeometricLie

universe i x y g r u v w t

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
  {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {α ι : Type*} {N : ℕ}
  (A : StandardDiagram.{i,x,y,t,_,_,_,_,_,_} ρ σ S M α ι)
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem labellings (P : LabelField π₀ π) : A.Labellings P :=
  ⟨regularLabelling P.grading π π₀ ρ S, regularLabelling P.grading π π₀ σ M,
    fun i => regularLabelling P.grading π π₀ (A.η i) (A.T i)⟩

/-- Local groups and orbital integrals for the ordinary term and for every
node of the stable recursion. The function on cocharacters is fixed before
choosing a field or a lift of the endoscopic parameter. -/
structure LocalData (π : UnramifiedQuotient F Γ) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (es : ∀ i, V ≃ₗ[ℝ] RealCocharacters (A.H i)) (χ : D.Y → ℂ) where
  image : RegularParameter π ρ S → RegularParameter π σ M
  projects : IsParameterProjection image
  C : LocalLevi π σ M
  U : LocalLieFamily C e
  character : ∀ b, (U.family.data (image b)).C → ℂ
  evaluates : ∀ b X, toralOrbit S X = b.val →
    ∀ R : U.OrdinaryChart (image b) X, R.Evaluates (character b) χ
  Ci : ∀ i, LocalLevi π (A.η i) (A.T i)
  Ui : ∀ i, LocalLieFamily (Ci i) (es i)

namespace LocalData

variable {A} {e : V ≃ₗ[ℝ] RealCocharacters D}
  {es : ∀ i, V ≃ₗ[ℝ] RealCocharacters (A.H i)} {χ : D.Y → ℂ}
  (X : A.LocalData π e es χ)

def realization : A.Realization π :=
  ⟨X.image, X.projects, X.U.family, X.character, fun i => (X.Ui i).family⟩

def Good : Prop :=
  X.U.ComparisonData ∧ ∀ i, (X.Ui i).ComparisonData

theorem supported (h : ToralIntegralStatement.{u}) : X.realization.Supported :=
  ⟨X.U.supported h, fun i => (X.Ui i).supported h⟩

section Comparison

variable {X} {Y : A.LocalData π' e es χ} (P : LabelField π₀ π) (Q : LabelField π₀ π')
  (H : WeightedFacetIndependenceStatement.{i,x,y,g,r,u,v,w})
  (hF : OrdinaryKernelStatement.{u}) (hL : OrdinaryKernelStatement.{v})
  (hX : X.Good) (hY : Y.Good)
  (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)

include H hF hL hX hY hg hr

theorem compare :
    A.OrdinaryComparison P Q X.realization Y.realization := by
  constructor
  · intro b c hm hb hc _
    exact LocalLieFamily.compared_projected H hF hL hX.1 hY.1 hg hr hm hb hc
      X.projects Y.projects (X.evaluates b) (Y.evaluates c)
  · intro i b c hm hb hc
    exact LocalLieFamily.compared_one H hF hL (hX.2 i) (hY.2 i) hg
      ((A.restrict i).e.finrank_eq.trans_le hr) hm hb hc

variable [Fintype ι]

include P Q

theorem all_of_integral (hT : ToralIntegralStatement.{v})
    (hx : ∀ b : IntegralRegularParameter π ρ S, X.realization.Equation b.val) :
    ∀ c, Y.realization.Equation c :=
  (compare P Q H hF hL hX hY hg hr).all_of_integral hg hr
    (A.labellings P) (A.labellings Q) (Y.supported hT) hx

theorem all_iff (hT : ToralIntegralStatement.{u}) (hT' : ToralIntegralStatement.{v}) :
    (∀ b, X.realization.Equation b) ↔ ∀ c, Y.realization.Equation c :=
  (compare P Q H hF hL hX hY hg hr).all_iff hg hr
    (A.labellings P) (A.labellings Q) (X.supported hT) (Y.supported hT')

end Comparison

attribute [local instance] LocalField.Laurent.valuativeRel

/-- Take the source to be the Laurent series field of the target residue field. -/
theorem of_laurent [Fintype ι] {X : A.LocalData π e es χ}
    {Y : A.LocalData (ComparisonFields.laurent π).other e es χ}
    (H : WeightedFacetIndependenceStatement.{i,x,y,g,u,u,u,w})
    (hF : OrdinaryKernelStatement.{u}) (hT : ToralIntegralStatement.{u})
    (hX : X.Good) (hY : Y.Good)
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField F)))
    (hr : Module.finrank ℤ D.X ≤ N)
    (hy : ∀ b : IntegralRegularParameter (ComparisonFields.laurent π).other ρ S,
      Y.realization.Equation b.val) :
    ∀ c, X.realization.Equation c :=
  all_of_integral (ComparisonFields.laurent π).second (ComparisonFields.laurent π).first
    H hF hF hY hX hg hr hT hy

end LocalData
end Langlands.Endoscopy.Weighted.StandardDiagram
