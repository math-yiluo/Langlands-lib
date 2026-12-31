import Langlands.Endoscopy.Transfer.InvariantChart
import Langlands.Endoscopy.LieTrace.OrbitalEscape
import Langlands.TraceFormula.Local.RaoLogarithmStatement

/-! # Shrinking invariant exponential charts around the unipotent set -/

open CategoryTheory AlgebraicGeometry Topology
namespace Langlands.Endoscopy.Transfer.Exponential
open GroupScheme Weighted TraceFormula.Local
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u

/-- An ordinary invariant chart can be chosen inside any saturation of an
identity neighborhood. It still covers all unipotents, with logarithms in
the derived Lie algebra indistinguishable from zero by scalar invariants. -/
def SmallInvariantChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom J.X.hom] [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (j : J ⟶ G), IsClosedSubgroup j → IsConnectedReductive J →
    Nonempty (Chart (Iso.refl J)) → ∀ W ∈ 𝓝 (1 : rationalPoints J),
    ∃ L : Chart (Iso.refl J),
      (∀ z ∈ L.V, ∃ g : rationalPoints J, g⁻¹ * z * g ∈ W) ∧
      ∀ z : rationalPoints J, IsUnipotentRational (rationalPoints.map j z) →
        ∃ v : L.U, (L.exp v).val = z ∧
          v.val ∈ LieAlgebra.derivedSeries F (RationalLie.Space J) 1 ∧
          LieTrace.NullDirection J v.val

#check SmallInvariantChartStatement

end Langlands.Endoscopy.Transfer.Exponential
