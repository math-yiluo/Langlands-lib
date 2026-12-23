import Langlands.Stabilization.Local.WeightedReal.FiniteWeightedTrace
import Langlands.Stabilization.Local.WeightedReal.WeightedBlockTrace
import Langlands.Representation.RealReductive.TraceInfinitesimalEquivalence

/-! # Compact type expansion of weighted traces -/

noncomputable section

open Langlands Langlands.Archimedean Langlands.RealReductive
open Langlands.Analysis.OperatorIdeals Langlands.Analysis.IsotypicBlockTrace

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

section Blocks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {F : Submodule ℂ V}

/-- Diagonal block of a weight defined on the algebraic space of finite vectors. -/
def weightOnType (p : F →ₗ[ℂ] F) [FiniteDimensional ℂ p.range] (W : F →ₗ[ℂ] F) :
    p.range →L[ℂ] p.range :=
  (p.rangeRestrict ∘ₗ W ∘ₗ p.range.subtype).toContinuousLinearMap

/-- Diagonal block of an operator on the whole Hilbert space. -/
def actionOnType (S : Submodule ℂ F) (ℓ : V →L[ℂ] S) (U : V →L[ℂ] V) : S →L[ℂ] S :=
  ℓ.comp (U.comp (F.subtypeL.comp S.subtypeL))

/-- Bounded extensions of the algebraic projections give the trace formula for
all trace class operators and for finite traces with equivariant weights. -/
def HasKTypeTraceExpansion [CompleteSpace V] {K : Type*} [Group K]
    (F : Submodule ℂ V) (ρ : Representation ℂ K F) : Prop :=
  ∃ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
    letI := ss
    let p := fun i : KFiniteDual.Block ρ => KFiniteDual.proj i
    ∃ hp : IsBlockFamily ρ p,
      letI := hp.fin
      ∃ ℓ : ∀ i, V →L[ℂ] (p i).range,
        (∀ i (x : F), (ℓ i x).val = p i x) ∧
        (∀ U : V →L[ℂ] V, IsTraceClass U →
          HasSum (fun i => LinearMap.trace ℂ (p i).range
            (actionOnType _ (ℓ i) U).toLinearMap) (operatorTrace U)) ∧
        ∀ (W : ρ.IntertwiningMap ρ) (U : V →L[ℂ] V) (c : ℂ),
          HasFiniteWeightedTrace F (F.subtype ∘ₗ W.toLinearMap) U c →
          HasSum (fun i => weightedBlock (V := ↥(p i).range) (weightOnType (p i) W.toLinearMap)
            (actionOnType _ (ℓ i) U)) c

end Blocks

/-- The expansion for the compact types of an admissible Hilbert representation
of a real reductive group, for the chosen maximal compact subgroup. -/
def KTypeTraceStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G),
    IsAdmissibleLC π.action R.maximalCompact →
    let F : Submodule ℂ π.Space := kFiniteVectors π.toFrechet.linearRepresentation R.maximalCompact
    HasKTypeTraceExpansion F
      (FiniteVectors.representation (π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype))

end Langlands.Stabilization.Local.WeightedReal
