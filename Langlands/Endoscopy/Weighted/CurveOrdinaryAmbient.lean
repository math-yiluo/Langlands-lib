import Langlands.Endoscopy.Weighted.CurveOrdinaryPlaces
import Langlands.Endoscopy.Weighted.OrdinaryAmbientPoint
import Langlands.Endoscopy.Weighted.GeometricOrbitCharts

/-! # Ordinary ambient groups in the geometric disc charts -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted.CurveFrame.OrdinaryPlaces
open CompletedLoops
attribute [local instance] placeAlgebra Langlands.LocalField.Laurent.valuativeRel
  Langlands.Henniart.Laumon.laurentSeriesAlgebra
variable {k : Type u} [Field k] [Finite k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] {δ : ∀ x : Places X, Coordinate X x.val}
  {n : Places X → ℕ} (B : ∀ x, BranchChoice X x (n x)) {H : CommGroupScheme X.left}
  (D : OrdinaryPlaces X δ H) (M : GroupScheme X.left)

private local instance finiteResidue (x : Places X) : Finite (X.left.residueField x.val) := by
  have := place_finite X x
  exact Module.finite_of_finite k

/-- Disc models for the local ambient groups. The comparison of integral models
is required at every place. Only the generic square concerns the centralizer. -/
structure AmbientModels where
  iso : ∀ x, (D.P x).C.G ≅ (baseChange (Spec.algebraMap
    (PowerSeries (X.left.residueField x.val)) (LaurentSeries (X.left.residueField x.val)))).obj
      (discGroup X δ x M)
  model : ∀ x, ∃ j : (discGroup X δ x M).X.left ⟶ (D.P x).C.B.group.X.left,
    UniversallyClosed j ∧ intoModel (iso x) ≫ j = intoModel (D.P x).C.B.genericIso.symm
  incl : ∀ x, discGroup X δ x H.toGrp ⟶ discGroup X δ x M
  comm : ∀ x, intoModel (D.iso x) ≫ (incl x).hom.hom.left =
    (D.P x).chart.ambient.hom.hom.left ≫ intoModel (iso x)

namespace AmbientModels
variable {D M} (A : D.AmbientModels M)

omit [Finite k] [SmoothOfRelativeDimension 1 X.hom] in
private theorem closure (x : Places X) :
    @IsAlgClosure (X.left.residueField x.val) (AlgebraicClosure k) _ _
      ((B x).embedding.toRingHom.toAlgebra) _ := by
  let := (B x).embedding.toRingHom.toAlgebra
  let : IsScalarTower k (X.left.residueField x.val) (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun z => ((B x).embedding.commutes z).symm
  exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) _⟩

/-- Use one Laurent expansion for the ambient group and its centralizer. -/
def point (x : Places X) : (D.P x).ambient ≃*
    (Loop.loop (discGroup X δ x M)).obj (B x).coeff := by
  let := (B x).embedding.toRingHom.toAlgebra
  let := closure B x
  exact (D.P x).ambientPoint (D.iso x) (A.iso x) (AlgebraicClosure k)

theorem point_integral (x : Places X) (g : (D.P x).ambient) :
    g ∈ (D.P x).subgroup.integral ↔
      A.point B x g ∈ Loop.integral (discGroup X δ x M) (B x).coeff := by
  let := (B x).embedding.toRingHom.toAlgebra
  let := closure B x
  let := (A.model x).choose_spec.1
  exact (D.P x).ambientPoint_integral (D.iso x) (A.iso x) (AlgebraicClosure k)
    (A.model x).choose (A.model x).choose_spec.2 g

theorem point_embed (x : Places X) (j : (D.P x).center) :
    A.point B x ((D.P x).orbits.orbits.embed j) = D.point B x j ≫ (A.incl x).hom.hom := by
  let := (B x).embedding.toRingHom.toAlgebra
  let := closure B x
  exact (D.P x).ambientPoint_embed (D.iso x) (A.iso x) (AlgebraicClosure k) (A.incl x) (A.comm x) j

/-- The ambient coordinates associated to the ordinary completed orbits. -/
def coordinates : (D.coordinates B).Ambient M where
  point := A.point B
  level := A.point_integral B
  incl := A.incl
  embed := A.point_embed B

end AmbientModels
end Langlands.Endoscopy.Weighted.CurveFrame.OrdinaryPlaces
