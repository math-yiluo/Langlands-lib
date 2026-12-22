import Langlands.Endoscopy.Archimedean.EllipticParameter

/-! # Complex height twists of normalized induction -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d

/-- A complex height character shifts the induction exponent by its restriction to
    the Levi split component. The resulting equivalence is isometric on the compact
    picture, and the two bounded commutants are linearly equivalent. -/
def HeightInductionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    {X : Type v} {B : TwistedSpace G X} {n : ℕ} (H : Height B n) (z : PW.Parameter n),
    (∀ g ∈ R.zeroGroup, H.group g = 0) ∧
    ∃ μ : P.ComplexDual, (∀ Y, μ Y = ∑ i, z i * H.group (P.splitPartExp Y) i) ∧
    ∀ (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
      (∃ e : (P.normalizedInduction σ (ν + μ)).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space,
        ∀ g x, e ((P.normalizedInduction σ (ν + μ)).action g x) =
          H.character z g • (P.normalizedInduction σ ν).action g (e x)) ∧
      Nonempty (commutingOperators (P.normalizedInduction σ (ν + μ)) ≃ₗ[ℂ]
        commutingOperators (P.normalizedInduction σ ν))

end Langlands.Endoscopy.Archimedean
