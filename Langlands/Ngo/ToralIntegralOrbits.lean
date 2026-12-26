import Langlands.Ngo.FiniteIntegralOrbits
import Langlands.GroupScheme.Lie.ElementCentralizerTorus

/-! # Integral finiteness from a torus stabilizer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit
universe u

/-- The inclusion of the given centralizer, transported from the fibre over
an identity test to the original group. -/
def Nonstandard.ReductiveLieOrbit.centralizerMap
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    {J : CommGroupScheme (Spec (.of k))} (d : ReductiveLieOrbit J) : J.toGrp ⟶ d.G :=
  d.centralizer.hom ≫ fibreInclusion d.lie.adjointAction d.point ≫ (baseChangeIdIso d.G).hom

/-- A torus stabilizer of the Lie section is a maximal torus containing the
tangent vector. This supplies regularity and hence finiteness for smooth models. -/
def ToralIntegralOrbitsStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (J : CommGroupScheme (Spec (.of k))) (_hJ : IsTorus J.toGrp) (d : ReductiveLieOrbit J),
    letI := d.reductive.isAffineHom
    let x := ((lieSectionEquiv d.lie).symm d.point).toMul
    (elementCentralizer d.G x).IsRepresentedBy d.centralizerMap ∧
    IsMaximalTorus d.centralizerMap ∧
    (∃ v : lieKernel J.toGrp k, targetMap d.centralizerMap k v = x) ∧
    d.HasRegularToralPoint ∧ (d.model.IsSmooth → d.integralOrbits.Finite)

end Langlands.Ngo
