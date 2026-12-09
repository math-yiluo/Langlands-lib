import Langlands.Representation.KFiniteDual
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.InnerType

/-! # Trace class and characters from a compact-type multiplicity bound -/

noncomputable section

open Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every continuous irreducible type `τ` of the full maximal compact subgroup
has finite multiplicity `n_τ`, with `n_τ ≤ C dim τ`. -/
def HasKTypeMultiplicityBound (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation G)
    (C : ℝ) : Prop :=
  ∀ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
    Representation.IsIrreducible (Langlands.KFiniteDual.matrixRep τ) →
    FiniteDimensional ℂ (intertwiners π.action R.maximalCompact d τ) ∧
      (Module.finrank ℂ (intertwiners π.action R.maximalCompact d τ) : ℝ) ≤ C * d

universe u v w

/-- An admissible Hilbert action in inner type with a linear bound on its
compact-type multiplicities has a global character and trace-class slice
operators. On the block of split action by `χ⁻¹`, the slice character has the
trace graph on tests covariant by `χ`. -/
def GlobalCharacterStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType →
    ∀ (π : HilbertRepresentation.{v, w} G) (C : ℝ),
      Langlands.Archimedean.IsAdmissible π.action R.maximalCompact →
      HasKTypeMultiplicityBound R π C →
      ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
        (μG : Measure G) [μG.IsHaarMeasure] (μ₀ : Measure R.zeroGroup) [μ₀.IsHaarMeasure],
        HasGlobalCharacter R π μG ∧
          ∀ (χ : R.splitComponent →* ℂˣ) (f : TestFunction R χ),
            IsTraceClass (integratedOperator π μ₀ f) ∧
              (HasSplitCharacter R π χ⁻¹ →
                HasTraceOn π.action R.zeroGroup μ₀ f (sliceCharacter π χ μ₀ f))

end Langlands.RealReductive
