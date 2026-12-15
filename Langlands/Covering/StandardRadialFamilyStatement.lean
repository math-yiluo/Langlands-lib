import Langlands.Covering.CentralCoverHarishChandraComponents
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

/-- A single ambient infinitesimal annihilator gives a finite radial space
for all the right translates of a family's standard constant terms. -/
def StandardRadialFamilyStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (P : StandardParabolicFamily F G) (J : StandardIndex F G P.i P.ν)
    (d : ℕ) (hG : SmoothOfRelativeDimension d G.X.hom) (hcG : AdelicDifferentialCommutator F G hG)
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
    IsFiniteCentralCovering π → ∀ (L : CoverStandardRadicalLifts P π σ)
    (B : Type v) (φ : B → E → ℂ) (hφ : ∀ b, IsSmoothFunction π (φ b)),
    (∀ b, IsLeftInvariantUnder σ.range (φ b)) →
    ∀ (I : Ideal (AdelicEnvelopingCenter F G hG)),
    Module.Finite ℂ (AdelicEnvelopingCenter F G hG ⧸ I.restrictScalars ℂ) →
    (∀ b, ∀ z ∈ I, coverEnvelopingValue hcG (hφ b) z.val = 0) →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun p : B × E =>
      fun x : (positiveCentralTorusPoints P.T P.i (P.l J ≫ P.p J)).comap π =>
        L.constantTerm J (φ p.1) (x.val * p.2)))

end Langlands.Covering.CentralCover
