import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Whittaker functionals on minimal principal series and the open Bruhat cell -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory _root_.Topology

universe u v b

/-- For a minimal parabolic pair with a generic cell and an irreducible unitary
representation `δ` of the zero Levi, consider a continuous Whittaker functional
which kills every section vanishing on the chosen slice. On sections with
compactly supported restriction to that slice it is given by a Jacquet integral
against some linear form `μ`. Vanishing on those sections implies it is zero. -/
def MinimalWhittakerBruhat : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (δ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (x : P.ComplexDual)
    (Λ : Whittaker.functionals U χ (Ind P δ x)),
    GenericCell B P c χ → P.IsMinimal → δ.IsUnitary → δ.IsIrreducible →
    Continuous[P.smoothInductionTopology δ x, inferInstance] Λ.val →
    (∀ F : P.normalizedInductionSmooth δ x,
      (∀ n : c.domain, F.val (n.val⁻¹ * c.long) = 0) → Λ.val F = 0) →
    (∃ μ : Module.Dual ℂ δ.Space, ∀ F : P.normalizedInductionSmooth δ x,
      HasCompactSupport (fun n : c.domain => F.val (n.val⁻¹ * c.long)) →
        Integrable (integrand c χ μ F) c.μ ∧ (∫ n, integrand c χ μ F n ∂c.μ) = Λ.val F) ∧
    ((∀ F : P.normalizedInductionSmooth δ x,
      HasCompactSupport (fun n : c.domain => F.val (n.val⁻¹ * c.long)) → Λ.val F = 0) → Λ = 0)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
