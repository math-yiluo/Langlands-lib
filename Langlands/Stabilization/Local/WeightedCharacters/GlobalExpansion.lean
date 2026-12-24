import Langlands.Stabilization.Local.WeightedCharacters.GlobalStable

/-! # Endoscopic global weighted characters and their Levi expansion -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory GlobalWeights Classical Finset

universe u v w e x t r k b i a y

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type x} {C : GlobalParameter.{w,e,x,t,r}} {S : UnramifiedSystem T E Λ}
    {W : Type y} [Group W] [TopologicalSpace W] {P : CentreTranslates W}

/-- The ambient elliptic translates, each with its transfer and its incidence
with the intermediate data indexed by the lower central translates. -/
structure GlobalExpansion (S : UnramifiedSystem T E Λ) (P : CentreTranslates W)
    (A : Tests.{u,v}) where
  Y : ↥P.S → Tests.{u,v}
  matching : ∀ j, Matching A (Y j)
  transfer : ∀ j, A.Q →ₗ[ℂ] (Y j).Q
  isTransfer : ∀ j, (matching j).IsTransfer (transfer j)
  G : ∀ j, StableLevis.{u,v,w,e,x,t,r,i,a} S (Y j)
  L : ∀ l, ↥(S.support l) → Elliptic W

namespace GlobalExpansion

variable {A : Tests.{u,v}} (D : GlobalExpansion.{u,v,w,e,x,t,r,i,a,y} S P A)

def upper (l : Λ) (z : ↥(S.support l)) : Finset ↥P.S :=
  univ.filter fun j => z ∈ (D.G j).lifts l

def row (l : Λ) (z : ↥(S.support l)) (h : Relative S l) (f : A.Q) (j : ↥P.S) :=
  ((D.G j).row l z h).eval (D.transfer j f)

/-- X.4.9 (5) before identifying the upper translates with those for the induced datum. -/
def mid (l : Λ) (z : ↥(S.support l)) (h : Relative S l) (f : A.Q) :=
  ∑ j ∈ D.upper l z, (P.G j).weight (D.L l z) * D.row l z h f j

variable {I : Type k} (B : StableWeights.{w,e,x,t,r,k,b} C S I) (d : WeightTree I)
    [MeasurableSpace E] (μ : ∀ l, Measure (Relative S l))

def Converges : Prop := ∀ j, (D.G j).Converges B d μ

/-- X.4.9 (3). -/
def endoscopic [Fintype Λ] (f : A.Q) :=
  P.sum fun j => (D.G j).stable B d μ (D.transfer j f)

/-- The integrand in X.4.9 (4)–(5). -/
def term (l : Λ) (z : ↥(S.support l)) (f : A.Q) (h : Relative S l) :=
  B.weight d l z h * D.mid l z h f

end GlobalExpansion

/-- Regroup the endoscopic global character by the Levi and lower translate. -/
def GlobalExpansionStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {Λ : Type x} [Fintype Λ]
    {C : GlobalParameter.{w,e,x,t,r}} {S : UnramifiedSystem T E Λ} {I : Type k}
    {W : Type y} [Group W] [TopologicalSpace W] {P : CentreTranslates W} {A : Tests.{u,v}}
    (D : GlobalExpansion.{u,v,w,e,x,t,r,i,a,y} S P A)
    (B : StableWeights.{w,e,x,t,r,k,b} C S I) (d : WeightTree I)
    (μ : ∀ l, Measure (Relative S l)), D.Converges B d μ →
    IsLinearMap ℂ (D.endoscopic B d μ) ∧ ∀ f,
      (∀ l z, Integrable (D.term B d l z f) (μ l)) ∧
      D.endoscopic B d μ f = ∑ l, ∑ z : ↥(S.support l), (D.L l z).weight P.M *
        ∫ h, D.term B d l z f h ∂μ l

end Langlands.Stabilization.Local.WeightedCharacters
