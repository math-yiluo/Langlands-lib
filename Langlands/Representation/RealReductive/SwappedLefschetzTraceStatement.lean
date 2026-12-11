import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.IntegratedOperator

/-! # Vanishing of the twisted trace on exchanged Harish-Chandra summands -/

open MeasureTheory Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An integrated test of finite left translation span has zero twisted trace when a
bounded operator exchanges two complementary Harish-Chandra submodules. -/
def SwappedLefschetzTraceStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (V : HilbertRepresentation.{v, w} G)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
    IsAdmissibleLC V.action R.maximalCompact → IsHarishChandraModuleOf R V.toFrechet ρ dπ →
    ∀ (U W : Submodule ℂ (harishChandraSpace R V.toFrechet)),
      IsGKSubmodule ρ dπ U → IsGKSubmodule ρ dπ W → IsCompl U W →
      ∀ (B : V.Space →L[ℂ] V.Space) (I : Module.End ℂ (harishChandraSpace R V.toFrechet)),
        (∀ x : harishChandraSpace R V.toFrechet, (I x).val = B x.val) →
        U.map I ≤ W → W.map I ≤ U →
        ∀ (H : Subgroup G), R.maximalCompact ≤ H →
          ∀ [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
            [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] (f : G → ℂ),
            Continuous (fun h : H => f h) → HasCompactSupport (fun h : H => f h) →
            (Submodule.span ℂ
              (Set.range fun k : R.maximalCompact => fun h : H => f ((k : G)⁻¹ * h))).FG →
            HasTwistedTraceOn V.action H μ f B 0

end Langlands.RealReductive
