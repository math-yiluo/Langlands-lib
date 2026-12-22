import Langlands.Stabilization.Global.HeckeReduction
import Langlands.Stabilization.Global.HeckeMultiplicity
import Langlands.TraceFormula.IsotypicTrace.OccurrenceCoefficients

/-! # Reindexing the ordinary discrete spectrum by linear parameters -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open scoped Classical
open Langlands.Endoscopy.Parameter.GlobalGL Langlands.Analysis
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Global

universe u i

namespace HeckeSimple

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} (G : HeckeSimple F K A N)

/-- Parameter contributions at a fixed radius, uniformly finite on Hecke bounds. -/
def ParameterExpansion (t : ℝ) (I : G.X.D.space →ₗ[ℂ] ℂ)
    (C : ℝ → G.X.U.ClassParts G.X.D) : Prop :=
  let term := G.P.form G.T.transfer.val C
  (∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
    HasSum (fun ψ : {ψ | G.P.t ψ = t} => term ψ.val f) (I f)) ∧
  ∀ b : G.X.D.Bound, ∃ U : Finset (LinearParameters A N),
    ∀ f : G.X.D.space, G.X.D.HasBound b f.val →
      ∀ ψ, G.P.t ψ = t → ψ ∉ U → term ψ f = 0

/-- The full discrete subspace for the canonical right regular action. -/
abbrev discrete := discretePart G.D.regular.ρ

/-- Isotypic parts above the two labels of a parameter. -/
abbrev selected (ψ : LinearParameters A N) :=
  G.D.parts G.T.transfer.val (G.P.t ψ) (G.P.c ψ)

/-- The closed sum inside the full ambient Hilbert space. -/
abbrev summand (ψ : LinearParameters A N) := space (G.selected ψ)

/-- The corresponding subspace of the discrete spectrum. -/
abbrev inside (ψ : LinearParameters A N) := (G.summand ψ).comap G.discrete.subtype

instance completeInside (ψ : LinearParameters A N) : CompleteSpace (G.inside ψ) := by
  have h : IsClosed (G.summand ψ : Set (MeasureTheory.Lp ℂ 2
      (Langlands.Global.RestrictionSplitCentre.canonicalMeasure F G.X.G))) := by
    apply Submodule.isClosed_topologicalClosure
  have hi : IsClosed (G.inside ψ : Set G.discrete) := h.preimage G.discrete.subtypeL.continuous
  exact hi.completeSpace_coe

/-- The isotypic partition, equivariant Hilbert direct sum and projection series. -/
structure Decomposition : Prop where
  empty : ∀ t c, ¬ G.P.Occurs t c → space (G.D.parts G.T.transfer.val t c) = ⊥
  unique : ∀ b : G.D.Parts, ∃! ψ, b ∈ G.selected ψ
  invariant : ∀ ψ g, ∀ x ∈ G.summand ψ, G.D.regular.ρ g x ∈ G.summand ψ
  orthogonal : Pairwise fun ψ φ => (G.summand ψ).IsOrtho (G.summand φ)
  span : (⨆ ψ, G.summand ψ).topologicalClosure = G.discrete
  hilbert : IsHilbertSum ℂ (fun ψ => G.inside ψ) (fun ψ => (G.inside ψ).subtypeₗᵢ)
  projections : ∀ x : G.discrete, HasSum (fun ψ => (G.inside ψ).starProjection x) x

end HeckeSimple

/-- Corollaries 3.4.2 and 3.4.3 after the support and exhaustion step.
The two conclusions use different hypotheses. -/
def HeckeExhaustionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} (G : HeckeSimple F K A N),
    Function.Injective G.P.c →
    (G.Exhaustive → G.D.Partition G.T.transfer.val → G.Decomposition) ∧
    (HeckeLevelsStatement → HeckeDescentStatement → HeckeTermStatement →
      HeckeSumStatement.{i,0} → HeckeComparisonStatement.{i,0} →
      G.Supported → ∀ (R : HeckeRanks F K A) (t : ℝ), 0 ≤ t →
        ∀ O : G.ProperSystem.{u,i} R t,
          G.ParameterExpansion t O.I G.invariant ∧ G.ParameterExpansion t O.L G.stable)

end Langlands.Stabilization.Global
