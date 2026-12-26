import Langlands.Ngo.Hitchin.TameInertiaAverage
import Langlands.Ngo.Hitchin.NeutralNorm
import Langlands.Ngo.Hitchin.FixedTorusSections

/-! # Smooth presentations from averaging on the infinitesimal kernels -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.TameInertia

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S : Scheme.{u}} {K W : CommGroupScheme S} {G : Type v} [Group G] [Fintype G]

def reduction (K : CommGroupScheme S) {U T : Over S} (t : U ⟶ T) :
    (T ⟶ K.X) →* (U ⟶ K.X) where
  toFun z := t ≫ z
  map_mul' := fun x y ↦ MonObj.comp_mul t x y
  map_one' := MonObj.comp_one t

abbrev action (a : G →* CategoryTheory.End K) (T : Over S) (g : G) :=
  PowerCoordinates.postcomp (a g).asHom T

def HasAveraging (a : G →* CategoryTheory.End K) : Prop :=
  ∀ {O : S.Opens} (hO : IsAffineOpen O) (D : Type u) [CommRing D] [Algebra Γ(S, O) D]
    (I : Ideal D), I ^ 2 = ⊥ →
    Nonempty (Averaging (reduction K (testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I)))
      (action a (testObj hO D)))

private theorem smooth_of_kernel [Smooth K.X.hom] [IsAffineHom W.X.hom]
    [LocallyOfFiniteType W.X.hom] (f : K ⟶ W)
    (hk : ∀ {O : S.Opens} (hO : IsAffineOpen O) (D : Type u) [CommRing D] [Algebra Γ(S, O) D]
      (I : Ideal D), I ^ 2 = ⊥ → ∀ (y : testObj hO D ⟶ W.X),
      testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I) ≫ y = 1 →
      ∃ z : testObj hO D ⟶ K.X, testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I) ≫ z = 1 ∧
        z ≫ (CommGroupScheme.groupHom f).hom.hom = y) :
    Smooth (CommGroupScheme.groupHom f).hom.hom.left := by
  let u := (CommGroupScheme.groupHom f).hom.hom
  have : LocallyOfFinitePresentation (u.left ≫ W.X.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFinitePresentation u.left :=
    _root_.AlgebraicGeometry.locallyOfFinitePresentation_of_comp _ W.X.hom
  apply NormLifting.smooth_of_liftsTests u
  intro O hO D _ _ I hI x y he
  obtain ⟨z, hz⟩ := NormLifting.lift hO hI x
  obtain ⟨r, hr, hru⟩ := hk hO D I hI ((z ≫ u)⁻¹ * y) (by
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hz, he, inv_mul_cancel])
  refine ⟨z * r, ?_, ?_⟩
  · rw [MonObj.comp_mul, hz, hr, mul_one]
  · unfold u
    rw [MonObj.mul_comp, hru, mul_inv_cancel_left]

variable (C : PowerCoordinates K W G) (a : G →* CategoryTheory.End K)

theorem fixedGroup_smooth [IsAffineHom K.X.hom] [Smooth K.X.hom] (h : HasAveraging a) :
    Smooth (C.fixedGroup a).X.hom := by
  have := C.smooth
  have : LocallyOfFinitePresentation (C.fixedGroup a).X.hom :=
    locallyOfFinitePresentation_kernel_of_source (CommGroupScheme.groupHom (C.coboundary a))
      (.inr inferInstance)
  apply NormLifting.smooth_of_test_points
  intro O hO D _ _ I hI x
  let j := (CommGroupScheme.groupHom (C.fixedInclusion a)).hom.hom
  let t := testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I)
  obtain ⟨z, hz⟩ := NormLifting.lift hO hI (x ≫ j)
  obtain ⟨A⟩ := h hO D I hI
  obtain ⟨w, hw, hfixed⟩ := A.fixed z (by
    intro g
    change t ≫ (z ≫ (CommGroupScheme.groupHom (a g).asHom).hom.hom) = t ≫ z
    rw [← Category.assoc]
    unfold t
    rw [hz]
    exact (C.fixed_points a _).mp ⟨x, rfl⟩ g)
  obtain ⟨u, hu⟩ := (C.fixed_points a w).mpr hfixed
  refine ⟨u, ?_⟩
  apply (cancel_mono (GroupScheme.kernelι (CommGroupScheme.groupHom (C.coboundary a))).hom.hom).mp
  change (_ ≫ u) ≫ (CommGroupScheme.groupHom (C.fixedInclusion a)).hom.hom = x ≫ j
  rw [Category.assoc, hu]
  exact hw.trans hz

theorem fixedNorm_smooth [IsAffineHom K.X.hom] [Smooth K.X.hom] (h : HasAveraging a) :
    Smooth (CommGroupScheme.groupHom (C.fixedNorm a)).hom.hom.left := by
  have := C.affine
  have := fixedGroup_smooth C a h
  apply smooth_of_kernel
  intro O hO D _ _ I hI y hy
  obtain ⟨A⟩ := h hO D I hI
  let j := (CommGroupScheme.groupHom (C.fixedInclusion a)).hom.hom
  obtain ⟨z, hz, hn⟩ := A.norm (y ≫ j) (by
    change testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I) ≫ (y ≫ j) = 1
    rw [← Category.assoc, hy, MonObj.one_comp]) ((C.fixed_points a _).mp ⟨y, rfl⟩)
  refine ⟨z, hz, ?_⟩
  apply (cancel_mono (GroupScheme.kernelι (CommGroupScheme.groupHom (C.coboundary a))).hom.hom).mp
  change (_ ≫ _) ≫ (CommGroupScheme.groupHom (C.fixedInclusion a)).hom.hom = y ≫ j
  rw [← comp_groupHom_comp, C.fixedNorm_inclusion, comp_groupHom_sum]
  exact hn

theorem relations_points {T : Over S} (w : T ⟶ W.X) :
    w ≫ (CommGroupScheme.groupHom (C.actionRelations a)).hom.hom =
      ∏ g : G, action a T g (C.pointsEquiv T w g) / C.pointsEquiv T w g := by
  rw [PowerCoordinates.actionRelations, PowerCoordinates.assemble, comp_groupHom_sum]
  apply Finset.prod_congr rfl
  intro g _
  rw [comp_groupHom_comp]
  let z := C.pointsEquiv T w g
  have he : z ≫ (CommGroupScheme.groupHom ((a g).asHom - 𝟙 K)).hom.hom =
      action a T g z / (z ≫ 𝟙 _) :=
    congrArg Additive.toMul (map_sub (evalPoint z) (a g).asHom (𝟙 K))
  rw [Category.comp_id] at he
  exact he

theorem differences_smooth [IsAffineHom K.X.hom] [Smooth K.X.hom] (h : HasAveraging a) :
    Smooth (CommGroupScheme.groupHom (C.toNormKernel a)).hom.hom.left := by
  have := C.affine
  have := C.smooth
  have := C.normKernel_affine a
  have : Smooth (C.normKernel a).X.hom :=
    MorphismProperty.of_isPullback (kernel_isPullback_scheme (CommGroupScheme.groupHom
      (C.fixedNorm a))) (fixedNorm_smooth C a h)
  apply smooth_of_kernel
  intro O hO D _ _ I hI y hy
  obtain ⟨A⟩ := h hO D I hI
  let j := (CommGroupScheme.groupHom (CommGroupScheme.kernelι (C.fixedNorm a))).hom.hom
  let t := testHom hO (Ideal.Quotient.mkₐ Γ(S, O) I)
  have hn : ∏ g : G, action a _ g (y ≫ j) = 1 := by
    change (∏ g : G, (y ≫ j) ≫ (CommGroupScheme.groupHom (a g).asHom).hom.hom) = 1
    rw [← comp_groupHom_sum, ← C.fixedNorm_inclusion, comp_groupHom_comp]
    unfold j
    rw [← comp_groupHom_comp y, CommGroupScheme.kernelι_comp, comp_groupHom_zero, MonObj.one_comp]
  obtain ⟨z, hz, hd⟩ := A.differences (y ≫ j) (by
    change t ≫ (y ≫ j) = 1
    unfold t
    rw [← Category.assoc, hy, MonObj.one_comp]) hn
  let w := (C.pointsEquiv (testObj hO D)).symm z
  have hw : C.pointsEquiv _ w = z := (C.pointsEquiv _).apply_symm_apply _
  refine ⟨w, ?_, ?_⟩
  · apply (C.pointsEquiv _).injective
    rw [map_one]
    funext g
    change (t ≫ w) ≫ (CommGroupScheme.groupHom (C.proj g)).hom.hom = 1
    rw [Category.assoc]
    change t ≫ (C.pointsEquiv _ w g) = 1
    rw [hw]
    exact hz g
  · apply (cancel_mono (GroupScheme.kernelι (CommGroupScheme.groupHom (C.fixedNorm a))).hom.hom).mp
    change (_ ≫ _) ≫ (CommGroupScheme.groupHom (CommGroupScheme.kernelι (C.fixedNorm a))).hom.hom =
      y ≫ j
    rw [← comp_groupHom_comp, C.toNormKernel_ι, relations_points, hw]
    exact hd

def neutralNorm [IsAffineHom K.X.hom] [Smooth K.X.hom] [GeometricallyConnected K.X.hom]
    (h : HasAveraging a) : C.NeutralNorm a := by
  have := C.affine
  have := C.smooth
  have := C.connected
  have := fixedGroup_smooth C a h
  have hq := fixedNorm_smooth C a h
  have hp := differences_smooth C a h
  have : Smooth (C.normKernel a).X.hom :=
    MorphismProperty.of_isPullback (kernel_isPullback_scheme (CommGroupScheme.groupHom
      (C.fixedNorm a))) hq
  have := C.normKernel_affine a
  let B := NeutralModel.ofSmooth (C.fixedGroup a)
  let D := NeutralModel.ofSmooth (C.normKernel a)
  exact ⟨B, D, B.factor (C.fixedNorm a), D.factor (C.toNormKernel a),
    B.factor_inclusion _, D.factor_inclusion _, B.factor_smooth _ hq, D.factor_smooth _ hp,
    B.factor_quotient _ hq, D.factor_quotient _ hp, inferInstance⟩

end Langlands.Ngo.Hitchin.TameInertia
