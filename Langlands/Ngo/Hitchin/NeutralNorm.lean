import Langlands.Ngo.Hitchin.GroupPowers
import Langlands.Ngo.Hitchin.NeutralModel
import Langlands.Ngo.Hitchin.SmoothNorm
import Langlands.Ngo.Hitchin.NeutralAffine

/-! # Smooth presentations of the two neutral groups of a norm -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.RelativeIdentityComponent
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.PowerCoordinates

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {S : Scheme.{u}} {K W : CommGroupScheme S} {G : Type v} [Group G] [Fintype G]
  (C : PowerCoordinates K W G) (a : G →* CategoryTheory.End K)

/-- The norm onto the neutral fixed group and the differences onto the neutral
part of the full norm kernel, with their smooth quotient properties. -/
structure NeutralNorm where
  fixed : NeutralModel (C.fixedGroup a)
  kernel : NeutralModel (C.normKernel a)
  norm : K ⟶ fixed.group
  diff : W ⟶ kernel.group
  norm_eq : norm ≫ fixed.inclusion = C.fixedNorm a
  diff_eq : diff ≫ kernel.inclusion = C.toNormKernel a
  norm_smooth : Smooth (CommGroupScheme.groupHom norm).hom.hom.left
  diff_smooth : Smooth (CommGroupScheme.groupHom diff).hom.hom.left
  norm_quotient : RelativeRoot.IsFppfQuotient
    (SubgroupFunctor.range (CommGroupScheme.groupHom (CommGroupScheme.kernelι (C.fixedNorm a))))
    (CommGroupScheme.groupHom norm)
  diff_quotient : RelativeRoot.IsFppfQuotient
    (SubgroupFunctor.range (kernelι (CommGroupScheme.groupHom (C.toNormKernel a))))
    (CommGroupScheme.groupHom diff)
  kernel_smooth : Smooth (C.normKernel a).X.hom

/-- Tame order suffices for both smooth presentations, including surjectivity
on the neutral parts. -/
def neutralNorm [IsAffineHom K.X.hom] [Smooth K.X.hom] [GeometricallyConnected K.X.hom]
    (hn : IsUnit (Fintype.card G : Γ(S, ⊤))) : C.NeutralNorm a := by
  have := C.affine
  have := C.smooth
  have := C.connected
  have := C.fixedGroup_smooth a hn
  have := C.normKernel_smooth a hn
  have := C.normKernel_affine a
  let B := NeutralModel.ofSmooth (C.fixedGroup a)
  let D := NeutralModel.ofSmooth (C.normKernel a)
  have hq := C.fixedNorm_smooth a hn
  have hp := C.toNormKernel_smooth a hn
  exact ⟨B, D, B.factor (C.fixedNorm a), D.factor (C.toNormKernel a),
    B.factor_inclusion _, D.factor_inclusion _, B.factor_smooth _ hq, D.factor_smooth _ hp,
    B.factor_quotient _ hq, D.factor_quotient _ hp, inferInstance⟩

namespace NeutralNorm

variable {C a} (N : C.NeutralNorm a)

/-- Inclusion of the neutral fixed subgroup into the induced group. -/
def inc : N.fixed.group ⟶ K := N.fixed.inclusion ≫ C.fixedInclusion a

instance inc_mono : Mono (CommGroupScheme.groupHom N.inc).hom.hom := by
  change Mono ((CommGroupScheme.groupHom N.fixed.inclusion).hom.hom ≫
    (kernelι (CommGroupScheme.groupHom (C.coboundary a))).hom.hom)
  have := N.fixed.open_inclusion
  have : Mono (CommGroupScheme.groupHom N.fixed.inclusion).hom.hom := Over.mono_of_mono_left _
  exact mono_comp _ _

theorem norm_inc : N.norm ≫ N.inc = C.fixedNorm a ≫ C.fixedInclusion a := by
  rw [inc, ← Category.assoc, N.norm_eq]

theorem relations : C.actionRelations a =
    N.diff ≫ N.kernel.inclusion ≫ CommGroupScheme.kernelι (C.fixedNorm a) := by
  rw [← Category.assoc, N.diff_eq, C.toNormKernel_ι]

variable {O : S.Opens} (hdim : topologicalKrullDim S ≤ 1) (hne : (O : Set S).Nonempty)

include hdim hne in
theorem neutral_kernel (hc : ∀ s ∈ O, ConnectedSpace (residueFiber (C.normKernel a).toGrp s).X.left) :
    NeutralInclusion N.kernel.inclusion := ⟨hdim, N.kernel.neutral, O, hne, hc⟩

include hdim hne in
theorem neutral_fixed (hc : ∀ s ∈ O, ConnectedSpace (residueFiber (C.fixedGroup a).toGrp s).X.left) :
    NeutralInclusion N.fixed.inclusion := ⟨hdim, N.fixed.neutral, O, hne, hc⟩

end NeutralNorm
end Langlands.Ngo.Hitchin.PowerCoordinates
