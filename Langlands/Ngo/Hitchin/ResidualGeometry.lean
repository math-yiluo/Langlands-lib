import Langlands.Ngo.Hitchin.ResidualSlice
import Langlands.Ngo.Hitchin.ResidualSeparated
import Langlands.Ngo.Hitchin.ProperFamily
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient

/-! # Geometry of the residual quotient from an étale cover of the translation kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct.ResidualProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

variable {S : Scheme.{u}} (R : ResidualProduct S)

/-- A smooth quotient of the framed Picard group in which the residual
translations parameterize the kernel étale surjectively. -/
structure ShiftQuotient where
  target : GroupScheme S
  separated : IsSeparated target.X.hom
  projection : R.framed.toGrp ⟶ target
  smooth : Smooth projection.hom.hom.left
  onto : Surjective projection.hom.hom.left
  parameter : R.group.X ⟶ (kernel projection).X
  factor : parameter ≫ (kernelι projection).hom.hom = R.shift
  etale : Etale parameter.left
  cover : Surjective parameter.left

namespace ShiftQuotient

variable {R} (C : R.ShiftQuotient)

/-- The parameter map is automatically a homomorphism, by cancellation
of the kernel inclusion. -/
theorem parameter_mul : IsMonHom C.parameter := by
  let := R.shift_mul
  apply Semidirect.isMonHom_of_mul_comp
  intro T x y
  apply (cancel_mono (kernelι C.projection).hom.hom).mp
  rw [Category.assoc, C.factor, MonObj.mul_comp, MonObj.mul_comp,
    Category.assoc, Category.assoc, C.factor]

def parameterHom : R.group ⟶ kernel C.projection :=
  letI := C.parameter_mul
  Grp.homMk C.parameter

attribute [local instance] separated smooth onto etale cover

variable [IsAffineHom R.localGroup.X.hom] [IsAffineHom R.frames.X.hom]
  [IsSeparated R.framed.X.hom]

/-- Over a locally Artinian base the étale cover of the kernel is finite.
Its own kernel is quasi-compact and étale over the base. -/
theorem finite [IsLocallyArtinian S] : IsFinite C.parameter.left := by
  have : IsSeparated (kernel C.projection).X.hom := by
    rw [← Over.w (kernelι C.projection).hom.hom]
    infer_instance
  have : QuasiCompact C.parameter.left := by
    have : QuasiCompact (C.parameter.left ≫ (kernel C.projection).X.hom) := by
      rw [Over.w]; infer_instance
    exact QuasiCompact.of_comp _ (kernel C.projection).X.hom
  have : Etale C.parameterHom.hom.hom.left := C.etale
  have : Surjective C.parameterHom.hom.hom.left := C.cover
  have : QuasiCompact C.parameterHom.hom.hom.left := ‹QuasiCompact C.parameter.left›
  have : IsFinite (kernel C.parameterHom).X.hom := by
    have h := kernel_isPullback_scheme C.parameterHom
    have : Etale (kernel C.parameterHom).X.hom :=
      MorphismProperty.of_isPullback (P := @Etale) h C.etale
    have : QuasiCompact (kernel C.parameterHom).X.hom :=
      MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
    exact IsFinite.of_locallyQuasiFinite _
  exact isFinite_of_finite_kernel C.parameterHom

variable [IsSeparated R.localSpace.hom]

include C in
theorem separatedStack [IsLocallyArtinian S] : IsSeparatedStack R.quotient := by
  let := C.finite
  exact R.separated_of_kernel C.projection C.parameter C.factor

variable [Smooth R.localGroup.X.hom] [Smooth R.frames.X.hom]

include C in
theorem deligneMumford : IsDeligneMumford R.quotient :=
  R.deligneMumford_of_kernel C.projection C.parameter C.factor

section Field

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : ResidualProduct (Spec (CommRingCat.of k))} (D : B.ShiftQuotient)
  [IsAffineHom B.localGroup.X.hom] [IsAffineHom B.frames.X.hom]
  [Smooth B.localGroup.X.hom] [Smooth B.frames.X.hom]
  [IsSeparated B.localSpace.hom] [IsSeparated B.framed.X.hom]
  [LocallyOfFiniteType B.localSpace.hom] [LocallyOfFiniteType B.framed.X.hom]

include D in
/-- A proper family of representatives suffices for properness once the
translations cover the kernel of the smooth quotient. -/
theorem properDM (P : ProperFamily B.quotient) :
    IsDeligneMumford B.quotient ∧ IsProperStack B.quotient :=
  ⟨D.deligneMumford, P.isProperStack B.artin D.separatedStack B.locallyOfFiniteType⟩

end Field
end ShiftQuotient
end Langlands.Ngo.Hitchin.DiscProduct.ResidualProduct
