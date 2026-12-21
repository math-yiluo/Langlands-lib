import Langlands.Stabilization.Global.HeckeTerm

/-! # The sum over endoscopic data at a Hecke level -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum

variable {F : Type} [Field F] [NumberField F]

/-- A family of endoscopic transfers, with a finite set of contributing data
at each admissible level. Used either for all data or for the proper ones. -/
structure HeckeSystem (X : HeckeStage F) (E : Type*) where
  Y : E → HeckeStage F
  M : ∀ e, HeckeMatching X (Y e)
  iota : E → ℂ
  active : Finset (FinitePlace F) → Finset E

namespace HeckeSystem
variable {X : HeckeStage F} {E : Type*} (B : HeckeSystem X E)

structure Admissible : Prop where
  lifts : ∀ e, (B.M e).Lifts
  level : ∀ S, X.V ⊆ S → ∀ e ∈ B.active S, (B.M e).AtLevel S
  inactive : ∀ S, X.V ⊆ S → ∀ f : X.Level S, ∀ e ∉ B.active S,
    (B.M e).orbital (includeLevel f) = 0

/-- Extra condition for the locally symmetric test spaces of §3.4. -/
def SymmetricTransfer (σ : ∀ e, HeckeData.Symmetries F (B.Y e).G) : Prop :=
  ∀ f : X.D.space, ∀ e, ∃ g : (B.Y e).D.symmetric (σ e),
    (B.M e).Matches f ⟨g.val, g.property.1⟩

abbrev Forms := ∀ e, (B.Y e).D.space →ₗ[ℂ] ℂ
abbrev Levels := ∀ e, (B.Y e).U.LevelParts (B.Y e).D
abbrev Classes := ∀ e, (B.Y e).U.ClassParts (B.Y e).D
abbrev Tests := ∀ e, (B.Y e).D.space

def Matching (S : Finset (FinitePlace F)) (f : X.Level S) (g : B.Tests) : Prop :=
  ∀ e ∈ B.active S, (B.M e).Matches (includeLevel f) (g e)

/-- Total endoscopic sum, before taking a Hecke component. -/
def Total (I : X.D.space →ₗ[ℂ] ℂ) (L : B.Forms) : Prop :=
  ∀ S, X.V ⊆ S → ∀ (f : X.Level S) (g : B.Tests), B.Matching S f g →
    I (includeLevel f) = ∑ e ∈ B.active S, B.iota e * L e (g e)

/-- The expression (3.3.7) with one specified family outside `S`. -/
def LevelIdentity (P : X.U.LevelParts X.D) (P' : B.Levels) : Prop :=
  ∀ S, X.V ⊆ S → ∀ (f : X.Level S) (g : ∀ e, (B.Y e).Level S),
    (∀ e ∈ B.active S, (B.M e).Matches (includeLevel f) (includeLevel (g e))) →
    ∀ a, P S f a = ∑ e ∈ B.active S, B.iota e * (B.M e).levelTerm (P' e S (g e)) a

/-- Simultaneous coefficient identity (3.3.10) for a quotient `q`,
specializing to (3.3.6) for `q = id`. -/
def ClassIdentity {Q : Type*} (q : ↥(X.U.CA X.D) → Q)
    (A : X.U.ClassParts X.D) (A' : B.Classes) : Prop :=
  ∀ S, X.V ⊆ S → ∀ (f : X.Level S) (g : B.Tests), B.Matching S f g →
    Finsupp.mapDomain q (A (includeLevel f)) =
      ∑ e ∈ B.active S, B.iota e • (B.M e).classTerm q (A' e (g e))

end HeckeSystem

/-- The endoscopic sum is an expansion in ambient Hecke eigenforms. -/
def HeckeSumStatement : Prop :=
  HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {E : Type*}
    (B : HeckeSystem X E), B.Admissible →
    (∀ S, X.V ⊆ S → ∀ (h : X.U.SphericalTest S) (f : X.Level S),
      ∃ u : X.Level S, u.val = convolve h f.val) →
    ∀ (I : X.D.space →ₗ[ℂ] ℂ) (L : B.Forms) (P' : B.Levels) (A' : B.Classes),
      B.Total I L → (∀ e, (B.Y e).StableExpansion (L e) (P' e) (A' e)) →
      (∀ S, X.V ⊆ S → ∀ f : X.Level S, ∃ g : ∀ e, (B.Y e).Level S,
        ∀ e, (B.M e).Matches (includeLevel f) (includeLevel (g e))) ∧
      ∃ (P : X.U.LevelParts X.D) (A : X.U.ClassParts X.D),
        ExpandsAt X.V I P ∧ Expands X.V I P A ∧ B.LevelIdentity P P' ∧
        B.ClassIdentity id A A' ∧ ∀ {Q : Type*} (q : ↥(X.U.CA X.D) → Q), B.ClassIdentity q A A'

end Langlands.Stabilization.Global
