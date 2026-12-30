import Langlands.Endoscopy.CoTempered.RationalAssembledIso

/-! # Testing morphisms against full terminal images -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Aubert.Twisted
universe u v

/-- A finite-length object is a retract of a sum of two assembled images with
finite-length coefficients, expressed without a choice of biproduct. -/
def InitialComponentTestsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G} [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {E : RationalRealization F H} {D : IndexTwo H}
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    (X : SmoothRep.{0,u,max (u+1) v} ℂ G), X.HasFiniteLength →
    ∃ Y Z : SmoothRep.{0,u,max (u+1) v} ℂ G, Y.HasFiniteLength ∧ Z.HasFiniteLength ∧
      ∃ (a : X ⟶ m.assembled.{u,v}.obj Y) (b : m.assembled.{u,v}.obj Y ⟶ X)
        (c : X ⟶ m.assembled.{u,v}.obj Z) (d : m.assembled.{u,v}.obj Z ⟶ X),
        a ≫ b + c ≫ d = 𝟙 X

end Langlands.Endoscopy.CoTempered
