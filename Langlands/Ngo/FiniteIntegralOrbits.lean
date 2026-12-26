import Langlands.Ngo.CompletedIntegralOrbits
import Langlands.Ngo.LieSectionCoordinates
import Langlands.Endoscopy.Weighted.RegularToralOrbitClosed

/-! # Finiteness of the integral orbits in a regular toral stable class -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open CategoryTheory AlgebraicGeometry MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.Weighted
universe u

attribute [local instance] fieldL algebraL

/-- The geometric base point is conjugate over the chosen separable closure
of the orbit datum to a toral vector with nonzero root differentials. -/
def Nonstandard.ReductiveLieOrbit.HasRegularToralPoint
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
    (d : ReductiveLieOrbit J) : Prop :=
  letI := d.reductive.isAffineHom
  ∃ (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k d.L)).obj d.G))
    (ξ : lieKernel p.torus.toGrp d.L),
    (∀ i, ((Lie.characterValue (p.rootDatum.root i) ξ.val : (DualNumber d.L)ˣ) :
      DualNumber d.L).snd ≠ 0) ∧
    ∃ g : GeometricLie.Points d.L d.G,
      d.G.adjoint d.L g (GeometricLie.extend d.L d.G ((lieSectionEquiv d.lie).symm d.point)).val =
        kernelBaseChangeLinearEquiv k d.L d.G d.L (toralVector p ξ)

/-- In a regular toral stable class, a smooth integral model has only finitely
many integral orbits on the integral Lie sections. -/
def FiniteIntegralOrbitsStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (J : CommGroupScheme (Spec (.of k))) (d : ReductiveLieOrbit J),
    d.model.IsSmooth → d.HasRegularToralPoint → d.integralOrbits.Finite

end Langlands.Ngo
