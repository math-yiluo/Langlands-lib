import Langlands.AbelianScheme.FiniteSeparableWeilRestrictionStatement
import Langlands.AbelianScheme.FieldAmpleExistenceProof
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSeparableField
import Langlands.AlgebraicGeometry.PointTopology.QuasiProjectiveWeilRestriction
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.CategoryTheory.CounitRepresentedGroupObject

/-! # Proof that Weil restriction along a finite separable field extension preserves abelian
schemes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology Langlands.CategoryTheory

set_option backward.isDefEq.respectTransparency false

/-- The Weil restriction of an abelian scheme along a finite separable field extension is an
abelian scheme, with the counit as its universal homomorphism. -/
theorem finiteSeparableWeilRestriction : FiniteSeparableWeilRestrictionStatement.{u} := by
  intro L L' _ _ _ hfin hsep B'
  let Y := B'.X
  -- Every finite set of points of `B'` lies in an affine open, because `B'` carries an ample
  -- line bundle.
  obtain ⟨M, hM⟩ := Langlands.GroupScheme.fieldAmpleExistence L' B'.toGrp
    inferInstance inferInstance inferInstance
  have hY : HasFiniteAffineNeighborhoods Y.left :=
    hasFiniteAffineNeighborhoods_of_immersion_into_ample (𝟙 _) M hM
  have hP : smoothProperGeometricallyConnected Y.hom :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  -- The Weil restriction, its counit and its universal property.
  let W := affineChartWeilRestriction L L' Y
  let ε₀ : (Over.pullback (Spec.algebraMap L L')).obj W ⟶ Y :=
    affineChartWeilRestrictionCounit L L' Y
  have h : ∀ T : Over (Spec (CommRingCat.of L)),
      Function.Bijective
        (fun p : T ⟶ W => (Over.pullback (Spec.algebraMap L L')).map p ≫ ε₀) := fun T =>
    (affineChartWeilRestrictionTestEquiv L L' Y hY T).bijective
  -- The group law represented through the counit.
  let : GrpObj W :=
    CounitRepresentedGroupObject.grpObj (Over.pullback (Spec.algebraMap L L')) Y W ε₀ h
  have hcomm : IsCommMonObj W :=
    CounitRepresentedGroupObject.isCommMonObj (Over.pullback (Spec.algebraMap L L')) Y W ε₀ h
  have hmon : IsMonHom ε₀ :=
    CounitRepresentedGroupObject.isMonHom (Over.pullback (Spec.algebraMap L L')) Y W ε₀ h
  -- The geometric properties.
  have hproper : IsProper W.hom := affineChartWeilRestriction_isProper L L' Y hP hY
  have : ConnectedSpace W.left := affineChartWeilRestriction_connectedSpace L L' Y hP hY
  have hgc : GeometricallyConnected W.hom :=
    Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_section W.hom
      η[W].left (Over.w η[W])
  let R : AbelianScheme (Spec (CommRingCat.of L)) :=
    { X := W
      comm := hcomm
      proper := hproper
      geometricallyConnected := hgc }
  let ε : (baseChange (Spec.algebraMap L L')).obj R ⟶ B' := Additive.ofMul (Grp.homMk ε₀)
  exact ⟨R, ε, h⟩

end Langlands.AbelianScheme
