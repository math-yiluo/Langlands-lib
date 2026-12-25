import Langlands.Endoscopy.Global.AuxiliaryInduction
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

/-- **The auxiliary group has the derived dimension of `G'`.** Each component of the auxiliary
group `G̃'` of a quasi-split auxiliary datum maps onto the unique component of the base
group by a flat surjective homomorphism with central kernel, and that component is isomorphic
to `G'`. -/
theorem Realization.QuasiSplitAuxiliary.derivedDimension_eq :
    Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F) := by
  intro S D R A i
  rw [Component.derivedDimension_eq_of_centralQuotient (A.extension.map i)
    (A.extension.kernel.embed i) (A.extension.kernel.central i) (A.extension.quotient i)]
  exact Component.derivedDimension_eq_of_iso (A.baseIso _)

end Langlands.Endoscopy.Global
