import Langlands.Covering.CentralCoverConstantTermSplitFiniteness

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory NumberField
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical CategoryTheory.MonObj ContDiff Manifold NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions

/-- A common cofinite annihilator for a family yields a single finite-dimensional
space of radial functions for every member and every right translate. -/
def PositiveLeviFamilyStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffine M.X.left]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.toGrp.X.left]
    (j : M ⟶ G) [IsClosedImmersion j.hom.hom.left] (τ : T.toGrp ⟶ M) (i : T.toGrp ⟶ G),
    τ ≫ j = i → IsSplitTorus T.toGrp → IsConnectedReductive M →
    ∀ (d m : ℕ) (hG : SmoothOfRelativeDimension d G.X.hom)
    (hM : SmoothOfRelativeDimension m M.X.hom) (hcG : AdelicDifferentialCommutator F G hG)
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (hπ : IsFiniteCentralCovering π)
    (B : Type v) (φ : B → E → ℂ) (hφ : ∀ b, IsSmoothFunction π (φ b))
    (I : Ideal (AdelicEnvelopingCenter F M hM)),
    Module.Finite ℂ (AdelicEnvelopingCenter F M hM ⧸ I.restrictScalars ℂ) →
    (∀ b, ∀ z ∈ I, coverLeviCenterOrbit hM hcG j hπ (hφ b) z = 0) →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun p : B × E =>
      fun x : (positiveCentralTorusPoints T i j).comap π => φ p.1 (x.val * p.2)))

end Langlands.Covering.CentralCover
