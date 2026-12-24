import Langlands.Stabilization.Global.HeckeConnected

/-! # The principal contribution in the critical comparison -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum HeckeDiagram

universe r u

/-- On a quasisplit site the principal contribution after any regrouping is
exactly the residual form in its given stable expansion. -/
def CriticalPrincipalStatement : Prop :=
  HeckeConnectedStatement.{r,u} → HeckeProperStatement.{r,u} →
  HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement → HeckeSumStatement.{0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{r,u} F ι}
    (D : HeckeDiagram A), D.Inputs → ∀ i (P : D.Principal i)
    (qs : (A.site i).S.G.toMultipleGroup.IsQuasiSplit),
    let X := D.X i
    let O := P.system
    let e : AllClasses (A.site i).S := .inl
      ⟨Setting.ClassesWith.mk (A.site i).S.principal (P.relevant qs), qs, P.relevant qs, rfl⟩
    O.Stabilizes (D.C i).invariant (D.R i) P.forms ∧ O.iota e = 1 ∧
    (∀ U, e ∈ O.active U) ∧
    ∀ (t : ℝ), 0 ≤ t → ∀ (R : O.Levels) (C : O.Classes),
      (∀ j, (O.Y j).StableExpansion (P.forms t j) (R j) (C j)) →
      ∀ (R₀ : X.U.LevelParts X.D) (C₀ : X.U.ClassParts X.D),
        X.StableExpansion (D.residual i t) R₀ C₀ →
        ∀ U, X.V ⊆ U → ∀ f : X.Level U,
          (∃ g : ∀ j, (O.Y j).Level U,
            ∀ j, (O.M j).Matches (includeLevel f) (includeLevel (g j))) ∧
          ∀ g : O.Tests, O.Matching U f g → ∀ {Q : Type} (q : ↥(X.U.CA X.D) → Q),
            (O.M e).classTerm q (C e (g e)) = Finsupp.mapDomain q (C₀ (includeLevel f))

end Langlands.Endoscopy.Tempered
