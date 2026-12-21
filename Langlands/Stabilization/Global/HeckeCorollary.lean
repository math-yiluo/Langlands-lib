import Langlands.Stabilization.Global.HeckeParameter

/-! # The specialization of the global comparison at a parameter -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u v

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{v}} {N : ℕ} {X Z : HeckeStage F} {E : Type u}

namespace HeckeSystem
variable (B : HeckeSystem X E)

/-- The fixed-radius inputs to the comparison, before specialization. -/
structure Stabilizes (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D)
    (L : ℝ → B.Forms) : Prop where
  admissible : B.Admissible
  trace : ∀ t, 0 ≤ t → ExpandsAt X.V (I t) (R t)
  total : ∀ t, 0 ≤ t → B.Total (I t) (L t)
  stable : ∀ t, 0 ≤ t → ∀ e, HeckeStage.StableReduction.{u} (B.Y e) (L t e)

/-- Level and global expansions in the same comparison for all radii. -/
structure Expansions (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D)
    (L : ℝ → B.Forms) (C : ℝ → X.U.ClassParts X.D)
    (R' : ℝ → B.Levels) (C' : ℝ → B.Classes) : Prop where
  trace : ∀ t, 0 ≤ t → Expands X.V (I t) (R t) (C t)
  support : ∀ t, 0 ≤ t → ∀ M, AutomorphicAt X.V M (R t) → AutomorphicSupport M (C t)
  stable : ∀ t, 0 ≤ t → ∀ e, (B.Y e).StableExpansion (L t e) (R' t e) (C' t e)
  level : ∀ t, 0 ≤ t → B.LevelIdentity (R t) (R' t)

/-- The stable form on one endoscopic datum, using the composite embedding. -/
def contribution (P : HeckeParameter Z K A N) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
    (C' : ℝ → B.Classes) (ψ : LinearParameters A N) (e : E) :
    (B.Y e).D.space →ₗ[ℂ] ℂ :=
  P.form (q ∘ (B.M e).T.transfer.val) (fun t => C' t e) ψ

/-- The comparison on arbitrary matching tests and its finite expression at each level. -/
structure Specializes (P : HeckeParameter Z K A N) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
    (C : ℝ → X.U.ClassParts X.D) (C' : ℝ → B.Classes) : Prop where
  classes : ∀ t, 0 ≤ t → B.ClassIdentity q (C t) (C' t)
  stable : ∀ ψ e, (B.Y e).Stable (B.contribution P q C' ψ e)
  level : ∀ ψ S, X.V ⊆ S → ∀ (f : X.Level S) (g : B.Tests), B.Matching S f g →
    P.form q C ψ (includeLevel f) =
      ∑ e ∈ B.active S, B.iota e * B.contribution P q C' ψ e (g e)
  full : ∀ ψ (f : X.D.space) (g : B.Tests), (∀ e, (B.M e).Matches f (g e)) →
    let term := fun e => B.iota e * B.contribution P q C' ψ e (g e)
    (Function.support term).Finite ∧ HasSum term (P.form q C ψ f)

end HeckeSystem

/-- The ambient level sum reduces to the unique automorphic family, or is
zero if no such family occurs at the stated level. -/
def HeckeParameter.Single (P : HeckeParameter Z K A N) (M : AutomorphicModel Z.D)
    (R : ℝ → Z.U.LevelParts Z.D) (C : ℝ → Z.U.ClassParts Z.D) : Prop :=
  (∀ t, 0 ≤ t → ∀ f : Z.D.space, ∀ c ∈ (C t f).support, ∃! ψ, P.c ψ = c) ∧
  ∀ (ψ : LinearParameters A N) S, Z.V ⊆ S →
    let T := {a : Z.U.CAAt Z.D S | a.val ∈ Z.U.CAutAt M S ∧ classOf a = P.c ψ}
    T.Subsingleton ∧
    ∀ f : Z.Level S,
      (∀ a ∈ T, P.form id C ψ (includeLevel f) = R (P.t ψ) S f a) ∧
      (T = ∅ → P.form id C ψ (includeLevel f) = 0)

/-- Arthur's (3.3.14) and (3.3.15), including the unitary choices of embedding. -/
def HeckeCorollaryStatement : Prop :=
  HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement →
  HeckeSumStatement.{u,0} → HeckeComparisonStatement.{u,0} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{v}} {N : ℕ} {Z : HeckeStage F}
    (P : HeckeParameter Z K A N),
    (∀ ψ, 0 ≤ P.t ψ) ∧
    (∀ {E : Type u} (B : HeckeSystem Z E) (I : ℝ → Z.D.space →ₗ[ℂ] ℂ)
      (R : ℝ → Z.U.LevelParts Z.D) (L : ℝ → B.Forms), B.Stabilizes I R L →
      ∃ C R' C', B.Expansions I R L C R' C' ∧ B.Specializes P id C C' ∧
        ∀ M, P.Classifies M → (∀ t, 0 ≤ t → AutomorphicAt Z.V M (R t)) → P.Single M R C) ∧
    ∀ (X : HeckeStage F) {E : Type u} (B : HeckeSystem X E) (I : ℝ → X.D.space →ₗ[ℂ] ℂ)
      (R : ℝ → X.U.LevelParts X.D) (L : ℝ → B.Forms), B.Stabilizes I R L →
      ∃ C R' C', B.Expansions I R L C R' C' ∧
        ∀ ξ : HeckeTransfer X.U X.D Z.U Z.D, B.Specializes P ξ.transfer.val C C'

end Langlands.Stabilization.Global
