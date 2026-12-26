import Langlands.Stabilization.Global.HeckeSphericalTensor
import Langlands.Stabilization.Global.HeckeOrdinary

/-! # Uniform spherical action at sufficiently large sets of places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Archimedean Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

universe z

/-- A single exceptional set suffices for all unitary irreducible test
actions, including those outside the ordinary discrete spectrum. -/
def HeckeUniformSphericalStatement : Prop :=
  HeckeOutsideHaarStatement →
  ∀ {F : Type} [Field F] [NumberField F] (X : HeckeStage F) [LocallyOfFiniteType X.G.X.hom],
    IsConnectedReductive X.G → X.D.X = ⊥ →
    ∃ V : Finset (FinitePlace F), X.V ⊆ V ∧
      ∀ {S : Finset (Place F)} {σ : HeckeData.Symmetries F X.G} (B : X.D.ProductAt σ S),
        (∀ v, Sum.inl v ∈ S) → V ⊆ finitePlacesIn S →
        (∀ p ∉ finitePlacesIn S, B.K p = X.U.K p) →
        ∀ {M : HaarData (AdelicGroupPoints F X.G)} {Q : Submodule ℂ (AdelicGroupPoints F X.G → ℂ)}
          (R : TestAction.{z} M Q), IsTopologicallyIrreducible R.π → R.PreservesInner →
          ∃ c, HasSphericalCharacter R.algebraic B.unitSubgroup (awayKernel F X.G S) c ⊤

end Langlands.Stabilization.Global
