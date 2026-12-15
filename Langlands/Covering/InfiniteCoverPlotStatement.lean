import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.Automorphic.GroupSchemeFiniteLevelSlices
import Langlands.Geometry.Manifold.LocalHomeomorphManifold

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Manifold ContDiff
namespace Langlands.Covering.CentralCover
open Langlands.Global Langlands.Automorphic.GroupSchemeFunctions

/-- A local isomorphism onto open subsets of the infinite points admits a Lie
atlas in which smooth functions descend as plot-smooth germs at the identity. -/
def InfiniteCoverPlotStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] (d : ℕ),
    SmoothOfRelativeDimension d G.X.hom →
    ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      (p : Γ →* InfiniteAdelicGroupPoints F G), IsLocalHomeomorph p →
      ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
        (_ : FiniteDimensional ℝ V) (_ : ChartedSpace V Γ),
        LieGroup 𝓘(ℝ, V) ∞ Γ ∧
        ∀ f : Γ → ℂ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f →
          ∃ h : InfinitePlotSmoothFunctions F G, ∀ᶠ x in 𝓝 (1 : Γ), f x = h.val (p x)

end Langlands.Covering.CentralCover
