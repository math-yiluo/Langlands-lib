import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Determination on sections with compact restriction to the open cell -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory _root_.Topology

universe u v b

/-- The restrictions of continuous Whittaker functionals to sections with compact
slice support determine them on the full minimal principal series. -/
def MinimalWhittakerDetermination : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (δ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (x : P.ComplexDual)
    (Λ : Whittaker.functionals U χ (Ind P δ x)),
    GenericCell B P c χ → P.IsMinimal → δ.IsUnitary → δ.IsIrreducible →
    Continuous[P.smoothInductionTopology δ x, inferInstance] Λ.val →
    (∀ F : P.normalizedInductionSmooth δ x,
      HasCompactSupport (fun n : c.domain => F.val (n.val⁻¹ * c.long)) → Λ.val F = 0) → Λ = 0

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
