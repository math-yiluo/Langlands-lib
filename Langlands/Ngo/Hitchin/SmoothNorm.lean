import Langlands.Ngo.Hitchin.NormLifting
import Langlands.Ngo.Hitchin.FixedNorm

/-! # Smoothness of fixed groups, norms and differences -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.PowerCoordinates

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S : Scheme.{u}} {K W : CommGroupScheme S} {G : Type v} [Group G] [Fintype G]
  (C : PowerCoordinates K W G) (a : G →* CategoryTheory.End K)

/-- The scheme kernel of the norm, including all components. -/
abbrev normKernel : CommGroupScheme S := CommGroupScheme.kernel (C.fixedNorm a)

/-- The negative diagonal on the norm kernel. -/
def negativeDiagonal : C.normKernel a ⟶ W :=
  CommGroupScheme.kernelι (C.fixedNorm a) ≫ (-(∑ g, C.single g))

theorem negativeDiagonal_comp : C.negativeDiagonal a ≫ C.toNormKernel a =
    Fintype.card G • 𝟙 (C.normKernel a) := by
  rw [negativeDiagonal, Category.assoc, C.kernel_diagonal]

variable [IsAffineHom K.X.hom] [Smooth K.X.hom]
  [LocallyOfFiniteType W.X.hom] (hn : IsUnit (Fintype.card G : Γ(S, ⊤)))

include hn in
/-- Lift a fixed point by taking the unique root of the norm of any lift. -/
theorem fixedGroup_smooth : Smooth (C.fixedGroup a).X.hom := by
  have : LocallyOfFinitePresentation (C.fixedGroup a).X.hom :=
    locallyOfFinitePresentation_kernel_of_source (CommGroupScheme.groupHom (C.coboundary a))
      (.inr inferInstance)
  apply NormLifting.smooth_of_test_points
  intro O hO D _ _ I hI x
  let j := (CommGroupScheme.groupHom (C.fixedInclusion a)).hom.hom
  let q := (CommGroupScheme.groupHom (C.fixedNorm a)).hom.hom
  let t := testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I)
  obtain ⟨z, hz⟩ := NormLifting.lift hO hI (x ≫ j)
  have hw : t ≫ ((z ≫ q) ≫ j) = (x ≫ j) ^ Fintype.card G := by
    rw [← Category.assoc, ← Category.assoc]
    unfold t
    rw [hz]
    unfold j q
    rw [← comp_groupHom_comp x (C.fixedInclusion a), C.inclusion_fixedNorm,
      NormLifting.comp_nsmul_id, MonObj.pow_comp]
  obtain ⟨w, ⟨hwt, hwn⟩, hu⟩ := NormLifting.lift_root hO hI hn _ _ hw
  have hf : ∀ g, w ≫ (CommGroupScheme.groupHom (a g).asHom).hom.hom = w := by
    intro g
    apply hu
    constructor
    · rw [← Category.assoc, hwt]
      exact (C.fixed_points a _).mp ⟨x, rfl⟩ g
    · rw [← MonObj.pow_comp, hwn]
      exact (C.fixed_points a _).mp ⟨z ≫ q, rfl⟩ g
  obtain ⟨u, h⟩ := (C.fixed_points a w).mpr hf
  refine ⟨u, ?_⟩
  apply (cancel_mono (GroupScheme.kernelι (CommGroupScheme.groupHom (C.coboundary a))).hom.hom).mp
  change (_ ≫ u) ≫ (CommGroupScheme.groupHom (C.fixedInclusion a)).hom.hom = x ≫ j
  rw [Category.assoc, h, hwt]

variable [IsSeparated W.X.hom]

include hn in
/-- The norm to the full fixed group is smooth. -/
theorem fixedNorm_smooth : Smooth (CommGroupScheme.groupHom (C.fixedNorm a)).hom.hom.left := by
  have := C.fixedGroup_smooth a hn
  exact NormLifting.smooth_of_nsmul _ _ hn (C.inclusion_fixedNorm a)

omit [Smooth K.X.hom] [LocallyOfFiniteType W.X.hom] in
theorem normKernel_affine : IsAffineHom (C.normKernel a).X.hom :=
  isAffineHom_kernel_of_closed (CommGroupScheme.groupHom (C.fixedNorm a))

include hn in
theorem normKernel_smooth : Smooth (C.normKernel a).X.hom :=
  MorphismProperty.of_isPullback (kernel_isPullback_scheme (CommGroupScheme.groupHom
    (C.fixedNorm a))) (C.fixedNorm_smooth a hn)

include hn in
/-- The differences map smoothly to the kernel of the norm. -/
theorem toNormKernel_smooth [Smooth W.X.hom] :
    Smooth (CommGroupScheme.groupHom (C.toNormKernel a)).hom.hom.left := by
  have := C.normKernel_smooth a hn
  have := C.normKernel_affine a
  exact NormLifting.smooth_of_nsmul _ _ hn (C.negativeDiagonal_comp a)

end Langlands.Ngo.Hitchin.PowerCoordinates
