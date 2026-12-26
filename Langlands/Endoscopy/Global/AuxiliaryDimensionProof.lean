import Langlands.Endoscopy.Global.AuxiliaryInduction
import Langlands.GroupScheme.LocalGroupIsoBaseChangeRecovery
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Derived.CentralQuotientDimension
import Langlands.GroupScheme.Derived.IsomorphismFunctoriality
import Langlands.GroupScheme.Rational.SubgroupIntersectionBaseChangeProperties

/-! # The auxiliary group `G̃'` has the derived dimension of `G'` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

/-- Isomorphic components have the same derived dimension. -/
theorem Component.derivedDimension_eq_of_iso {C C' : Component F} (e : C.G ≅ C'.G) :
    C.derivedDimension = C'.derivedDimension := by
  unfold Component.derivedDimension
  have := C.reductive.isAffineHom
  have := C.derived.1.isAffineHom
  have := C'.reductive.isAffineHom
  have := C'.derived.1.isAffineHom
  exact GroupScheme.Lie.dimension_eq_of_iso (C.derived.mapIso C'.derived e)

/-- A flat surjective homomorphism of components whose kernel is the image of a central
subgroup preserves the derived dimension. -/
theorem Component.derivedDimension_eq_of_centralQuotient {C C' : Component F}
    (q : C.G ⟶ C'.G) {Z : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ C.G)
    (hz : GroupScheme.IsCentral z)
    (hq : GroupScheme.RelativeRoot.IsFppfQuotient (GroupScheme.SubgroupFunctor.range z) q) :
    C.derivedDimension = C'.derivedDimension := by
  unfold Component.derivedDimension
  have := C.reductive.isAffineHom
  have := C.derived.1.isAffineHom
  have := C'.reductive.isAffineHom
  have := C'.derived.1.isAffineHom
  have : Flat q.hom.hom.left := hq.1
  have : Surjective q.hom.hom.left := hq.2.1
  exact GroupScheme.IsDerivedSubgroup.lieDimension_eq_of_central_quotient C.reductive
    C'.reductive C.derived C'.derived q
    (GroupScheme.RelativeRoot.IsFppfQuotient.mem_center_of_comp_eq_one hz hq)

end Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

open Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F]

open Langlands.GroupScheme

/-- The simply connected covers of any two components become isomorphic over the
algebraic closure by the frame. Here they already identify with the derived groups. -/
theorem Realization.QuasiSplitAuxiliary.componentDimension {S : Setting F} {D : S.Datum}
    {R : Realization D} (A : R.QuasiSplitAuxiliary) (i j : A.H.Index) :
    (A.H.component i).derivedDimension = (A.H.component j).derivedDimension := by
  obtain ⟨f, _, _⟩ := A.H.isClass
  have hπ := A.simplyConnected
  let B := GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
  let e : B.obj (A.H.component i).der ≅ B.obj (A.H.component j).der :=
    (B.mapIso (asIso (A.H.component i).π)).symm ≪≫ (f.ψsc j i).toBaseChangeIso ≪≫
      B.mapIso (asIso (A.H.component j).π)
  have ambient (k : A.H.Index) := (A.H.component k).reductive.isAffineHom
  have aff (k : A.H.Index) := (A.H.component k).derived.1.isAffineHom
  have ft (k : A.H.Index) : LocallyOfFiniteType (A.H.component k).der.X.hom := by
    have hsm := (A.H.component k).reductive.smooth
    have hcl : IsClosedImmersion (A.H.component k).d.hom.hom.left := (A.H.component k).derived.1
    have hft : LocallyOfFiniteType (A.H.component k).G.X.hom := inferInstance
    have hftd : LocallyOfFiniteType (A.H.component k).d.hom.hom.left := inferInstance
    rw [← (A.H.component k).d.hom.hom.w]
    infer_instance
  have bc (k : A.H.Index) : IsAffineHom (B.obj (A.H.component k).der).X.hom :=
    TorusExistence.isAffineHom_baseChange _ _
  have dim (k : A.H.Index) : Lie.dimension (B.obj (A.H.component k).der) =
      (A.H.component k).derivedDimension :=
    TorusExistence.finrank_lieKernel_baseChange _ (AlgebraicClosure F)
  exact (dim i).symm.trans ((Lie.dimension_eq_of_iso e).trans (dim j))

/-- The designated projection is a central quotient onto the realized group up to
isomorphism. The frame transports the resulting dimension equality to the whole family. -/
theorem Realization.QuasiSplitAuxiliary.derivedDimension_eq :
    Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F) := by
  intro S D R A i
  rw [A.componentDimension i A.index,
    Component.derivedDimension_eq_of_centralQuotient (A.extension.map A.index)
      (A.extension.kernel.embed A.index) (A.extension.kernel.central A.index)
      (A.extension.quotient A.index)]
  exact Component.derivedDimension_eq_of_iso A.imageIso

end Langlands.Endoscopy.Global
