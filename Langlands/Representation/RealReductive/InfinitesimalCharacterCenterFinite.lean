import Langlands.Representation.Archimedean.RealGenericLargeReduction
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement

/-!
# Vectors are `Z(𝔤_ℂ)`-finite under an infinitesimal character

If an action of `𝔤_ℂ` on a complex vector space has an infinitesimal character, every element
of the centre `Z(𝔤_ℂ)` of the enveloping algebra acts by a scalar, so the `Z(𝔤_ℂ)`-span of
any vector `v` lies in the line `ℂ ∙ v`. Hence every vector is `Z(𝔤_ℂ)`-finite in the sense of
`IsEnvelopingCenterFinite`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Under an action of `𝔤_ℂ` with an infinitesimal character, every vector spans a
finite-dimensional space under `Z(𝔤_ℂ)`: the centre acts on it by scalars. -/
theorem isEnvelopingCenterFinite_of_hasInfinitesimalCharacter {W : Type w} [AddCommGroup W]
    [Module ℂ W] (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hinf : Langlands.Archimedean.HasInfinitesimalCharacter dπ) (v : W) :
    IsEnvelopingCenterFinite R dπ v := by
  have hle : Submodule.span ℂ (Set.range fun z : R.envelopingCenter =>
      UniversalEnvelopingAlgebra.lift ℂ dπ
        (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) v) ≤ ℂ ∙ v := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := hinf z z.2
    change Langlands.Archimedean.envelopingAction dπ z v ∈ ℂ ∙ v
    rw [hc, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
  exact Submodule.finiteDimensional_of_le hle

end Langlands.RealReductive
