import Langlands.Stabilization.Global.HeckeSystem

/-! # Stable Hecke components and comparison at a fixed radius -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u v
variable {F : Type} [Field F] [NumberField F]

namespace HeckeStage
variable {X : HeckeStage F} {Q : Type v}

/-- Combine the coefficients in each fibre of `q`. -/
def regroup (q : ↥(X.U.CA X.D) → Q) (A : X.U.ClassParts X.D) :
    X.D.space →ₗ[ℂ] (Q →₀ ℂ) :=
  (Finsupp.lmapDomain ℂ ℂ q).comp A

/-- One linear form in (3.3.8) or (3.3.9), including an empty fibre. -/
def component (q : ↥(X.U.CA X.D) → Q) (A : X.U.ClassParts X.D) (c : Q) :
    X.D.space →ₗ[ℂ] ℂ :=
  (Finsupp.lapply c).comp (X.regroup q A)

/-- A decomposition after regrouping, including uniformity and stability. -/
structure Grouped (q : ↥(X.U.CA X.D) → Q) (I : X.D.space →ₗ[ℂ] ℂ)
    (A : X.U.ClassParts X.D) : Prop where
  total : ∀ f : X.D.space, (X.regroup q A f).sum (fun _ z => z) = I f
  bound : ∀ b : X.D.Bound, ∃ C : Finset Q, ∀ f : X.D.space, X.D.HasBound b f.val →
    (X.regroup q A f).support ⊆ C
  fibre : ∀ f : X.D.space, ∀ c : Q,
    X.component q A c f = (A f).sum (fun a z => if q a = c then z else 0)
  stable : X.Stable A → ∀ c : Q, X.Stable (X.component q A c)

/-- The induction underlying the stable distribution of a connected quasisplit
 group. Each step uses (3.2.3) for the difference between the trace and the
 stable term, with only proper data in the sum. -/
inductive StableReduction : (X : HeckeStage F) → (X.D.space →ₗ[ℂ] ℂ) → Prop where
  | subtract {X : HeckeStage F} {E : Type u} (B : HeckeSystem X E)
      (I L : X.D.space →ₗ[ℂ] ℂ) (P : X.U.LevelParts X.D) (L' : B.Forms)
      (trace : ExpandsAt X.V I P) (stable : X.Stable L) (spherical : X.Spherical)
      (transfer : B.Admissible) (total : B.Total (I - L) L')
      (proper : ∀ e, StableReduction (B.Y e) (L' e)) : StableReduction X L

end HeckeStage

/-- The Hecke decomposition of stable forms and the comparison for all
classes, assuming stabilization at the given radius. -/
def HeckeComparisonStatement : Prop :=
  HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement → HeckeSumStatement.{u,v} →
  ∀ {F : Type} [Field F] [NumberField F] (X : HeckeStage F),
    (∀ L : X.D.space →ₗ[ℂ] ℂ, HeckeStage.StableReduction.{u} X L →
      ∃ P A, X.StableExpansion L P A) ∧
    (∀ (I : X.D.space →ₗ[ℂ] ℂ) (P : X.U.LevelParts X.D) (A : X.U.ClassParts X.D),
      Expands X.V I P A → ∀ {Q : Type v} (q : ↥(X.U.CA X.D) → Q), X.Grouped q I A) ∧
    (∀ {E : Type u} (B : HeckeSystem X E) (I : X.D.space →ₗ[ℂ] ℂ) (P : X.U.LevelParts X.D)
      (L : B.Forms), ExpandsAt X.V I P → B.Admissible → B.Total I L →
      (∀ e, HeckeStage.StableReduction.{u} (B.Y e) (L e)) →
      ∃ A, Expands X.V I P A ∧
        (∀ M, AutomorphicAt X.V M P → AutomorphicSupport M A) ∧
        ∀ (P' : B.Levels) (A' : B.Classes), (∀ e, (B.Y e).StableExpansion (L e) (P' e) (A' e)) →
          B.LevelIdentity P P' ∧ B.ClassIdentity id A A' ∧
          ∀ {Q : Type v} (q : ↥(X.U.CA X.D) → Q), B.ClassIdentity q A A')

end Langlands.Stabilization.Global
