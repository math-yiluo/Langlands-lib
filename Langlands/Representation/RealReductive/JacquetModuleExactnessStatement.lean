import Langlands.Representation.RealReductive.JacquetModule

/-! # Exactness of the contravariant Jacquet module -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

/-- For a parabolic pair `P` and an injective intertwiner `f : X → Y` into a `(𝔤_ℂ, K)`-module
`Y` that is finitely generated over `U(𝔫_ℂ)`, restriction along `f` maps the Jacquet module
`Y^*[𝔫]` onto `X^*[𝔫]`: every linear form on `X` vanishing on some `𝔫^k X` is `μ ∘ f` for a
linear form `μ` on `Y` vanishing on some `𝔫^p Y`. This is the right exactness of the
contravariant functor `V ↦ V^*[𝔫]`; its left exactness is formal. -/
def JacquetModuleExactnessStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (X : GKModule.{u, v, w} R) (Y : GKModule.{u, v, w'} R),
      Y.IsNilradicalFinitelyGenerated P →
      ∀ f : X.Space →ₗ[ℂ] Y.Space, X.IsIntertwiner Y f → Function.Injective f →
        ∀ l ∈ X.jacquetModule P, ∃ μ ∈ Y.jacquetModule P, μ ∘ₗ f = l

end Langlands.RealReductive
