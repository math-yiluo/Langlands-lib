import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Additivity of integrated traces

For groups of inner type, traces of admissible Hilbert representations are additive
and invariant under infinitesimal equivalence.
-/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For groups of inner type and a fixed smooth compactly supported test function,
traces are additive along a closed invariant subspace and its quotient, agree under
infinitesimal equivalence, and factor through the finite-length Grothendieck group. -/
def TraceAdditivityStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  R.IsInnerType →
  ∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
  ∀ (f : G → ℂ), (letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) → HasCompactSupport f →
  let Admissible := fun (V : HilbertRepresentation.{v, w} G) =>
    IsAdmissibleLC V.action R.maximalCompact
  let HasTrace := fun (V : HilbertRepresentation.{v, w} G) =>
    HasTraceOn V.action (⊤ : Subgroup G) μ f
  (∀ (W V Q : HilbertRepresentation.{v, w} G)
      (i : W.Space →L[ℂ] V.Space) (q : V.Space →L[ℂ] Q.Space), Admissible V →
    (∀ g x, i (W.action g x) = V.action g (i x)) →
    (∀ g x, q (V.action g x) = Q.action g (q x)) →
    Function.Injective i → Function.Surjective q →
    LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap →
    ∀ c, HasTrace V c → ∃ a b, HasTrace W a ∧ HasTrace Q b ∧ c = a + b) ∧
  (∀ (V W : HilbertRepresentation.{v, w} G), Admissible V → Admissible W →
    ∀ (ρV : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
      (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
      (hV : IsHarishChandraModuleOf R V.toFrechet ρV dV)
      (ρW : Representation ℂ R.maximalCompact (harishChandraSpace R W.toFrechet))
      (dW : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R W.toFrechet))
      (hW : IsHarishChandraModuleOf R W.toFrechet ρW dW),
    (GKModule.ofRepresentation V.toFrechet ρV dV hV).IsEquivalent
      (GKModule.ofRepresentation W.toFrechet ρW dW hW) →
    ∀ a b, HasTrace V a → HasTrace W b → a = b) ∧
  ∃ trace : grothendieckGroup.{u, v, w} R →+ ℂ,
    ∀ (V : HilbertRepresentation.{v, w} G), Admissible V →
    ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
      (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
      (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
    let X := GKModule.ofRepresentation V.toFrechet ρ dπ h
    ∀ (hX : X.IsAdmissible ∧ X.HasFiniteLength) (c : ℂ), HasTrace V c →
      trace (grothendieckGroup.ofObject R ⟨X, hX⟩) = c

end Langlands.RealReductive
