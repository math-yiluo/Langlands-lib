import Langlands.Representation.RealReductive.HilbertSmoothAction
import Langlands.Representation.RealReductive.MinimalParabolicSimpleRoots

/-! # Transferring derivatives of generic Whittaker functionals on the split torus -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open HilbertSmooth Module

universe u v b

/-- On inverse split translates, differentiation of a generic Whittaker functional
can be replaced by a fixed linear combination of derivatives of the input vector. -/
def WhittakerSplitDerivatives : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (π : HilbertRepresentation.{v,b} G)
    (ω : Dual ℂ (HilbertSmooth R π)),
    (∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical → ∃ z : ℂ, ω.comp (operator R π X) = z • ω) →
    (∀ α ∈ P.simpleRestrictedRoots, ∃ X : R.lieAlgebra, (X : 𝔸) ∈ P.rootSpace α ∧
      ∃ z : ℂ, z ≠ 0 ∧ ω.comp (operator R π X) = z • ω) →
    ∀ L ∈ Submodule.span ℂ (Set.range fun w => ω.comp (word R π w)),
      ∃ D ∈ Submodule.span ℂ (Set.range (word R π)), ∀ (H : P.splitPart) (x : HilbertSmooth R π),
        L (action R π (R.exp ⟨H, P.splitPart_le H.property⟩)⁻¹ x) =
          ω (action R π (R.exp ⟨H, P.splitPart_le H.property⟩)⁻¹ (D x))

end Langlands.RealReductive.ParabolicPair
