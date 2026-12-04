import Langlands.GroupScheme.Absolute.SolvableComplementOfQuotient
import Langlands.GroupScheme.Absolute.SolvableUnipotentFactorizationProof
import Langlands.GroupScheme.Absolute.RationalPointClosureSolvable
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.KernelPresentation
import Langlands.GroupScheme.Lie.SurjectiveDifferentialProof
import Langlands.GroupScheme.SubgroupFunctor.UnipotentKernelCell
import Langlands.GroupScheme.SubgroupIntersection
import Langlands.GroupScheme.Torus.UnipotentQuotientMaximalSplit
import Langlands.GroupScheme.Torus.WeylGroupSchemeQuotientPoints
import Langlands.GroupScheme.SchemeActionProperFixedFromAffine
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.SplitReflection
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof

/-! # Lifting split tori through smooth homomorphisms with unipotent kernel -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Over an algebraically closed field, any split subtorus of the target of
a smooth homomorphism with unipotent kernel lifts to a closed split subtorus
of the source. The kernel may be disconnected. -/
def SmoothUnipotentTorusLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (H Q : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] [IsAffineHom Q.X.hom]
    (q : H ⟶ Q), Smooth q.hom.hom.left → IsUnipotent (kernel q) →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of k))) (i : S.toGrp ⟶ Q),
      IsSplitSubtorus i →
      ∃ j : S.toGrp ⟶ H, IsClosedSubgroup j ∧ j ≫ q = i

/-- Rational points are functorial. -/
private theorem rationalPoints_map_comp_apply_aux {k : Type u} [CommRing k]
    {G H K : GroupScheme (Spec (CommRingCat.of k))}
    (f : G ⟶ H) (g : H ⟶ K) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

set_option maxHeartbeats 1650000 in
/-- The identity component of the torus preimage is solvable. A maximal
torus of this component surjects onto the target torus by the unipotent
factorization of its rational points. -/
theorem smoothUnipotentTorusLift : SmoothUnipotentTorusLiftStatement.{u} := by
  intro k _ _ H Q _ _ _ q hq hK S i hi
  let P := subgroupIntersection q i
  let a := subgroupIntersectionFst q i
  let b := subgroupIntersectionSnd q i
  have hab : a ≫ q = b ≫ i := subgroupIntersection_condition q i
  have ha : IsClosedSubgroup a := isClosedSubgroup_subgroupIntersectionFst q hi.2
  let : IsClosedImmersion a.hom.hom.left := ha
  let : Smooth b.hom.hom.left :=
    MorphismProperty.of_isPullback (subgroupIntersection_isPullback_scheme q i) hq
  let : Smooth S.toGrp.X.hom := hi.1.smooth
  let : IsAffineHom S.toGrp.X.hom := hi.1.isReductive.isAffineHom
  let : ConnectedSpace S.toGrp.X.left := hi.1.connectedSpace
  let : IsAffineHom P.X.hom := by rw [← Over.w a.hom.hom]; infer_instance
  let : Smooth P.X.hom := by rw [← Over.w b.hom.hom]; infer_instance
  let P₀ := identityComponent P
  let d := identityComponentι P
  let a₀ := d ≫ a
  let b₀ := d ≫ b
  have hab₀ : a₀ ≫ q = b₀ ≫ i := by
    change (d ≫ a) ≫ q = (d ≫ b) ≫ i
    rw [Category.assoc, hab, Category.assoc]
  have ha₀ : IsClosedSubgroup a₀ :=
    (IdentityComponent.isClosedSubgroup_identityComponentι P).comp ha
  have hb₀ : Smooth b₀.hom.hom.left := by
    change Smooth (d.hom.hom.left ≫ b.hom.hom.left)
    infer_instance
  let : Smooth b₀.hom.hom.left := hb₀
  let : Smooth (kernel b₀).X.hom := SubgroupFunctor.KernelCell.smooth_kernel b₀
  let : IsAffineHom (kernel b₀).X.hom := isAffineHom_kernel_of_closed b₀
  let : IsAffineHom (kernel q).X.hom := isAffineHom_kernel_of_closed q
  let : LocallyOfFiniteType (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  let m := SubgroupFunctor.KernelCell.kernelHom b₀ q a₀ i hab₀
  have hm : IsClosedSubgroup m :=
    SubgroupFunctor.KernelCell.isClosedSubgroup_kernelHom b₀ q a₀ i hab₀ ha₀
  have hK₀ := unipotentClosedSubgroup k (kernel q) (kernel b₀) m hm hK
  let : Group.IsSolvable (rationalPoints (kernel b₀)) :=
    (isSolvableGroupScheme_of_isUnipotent hK₀).rationalPoints
  let : Group.IsSolvable (rationalPoints S.toGrp) := by
    change Group.IsSolvable (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S.X)
    infer_instance
  have hsolv : IsSolvableGroupScheme P₀ := by
    apply (isSolvableGroupScheme_iff_isSolvable_points P₀).mpr
    apply Group.isSolvable_of_ker_le_range (rationalPoints.map (kernelι b₀)) (rationalPoints.map b₀)
    intro x hx
    exact (mem_range_kernelι_iff b₀ x).mpr hx
  obtain ⟨T, t, ht⟩ := TorusExistence.exists_isMaximalTorus P₀
  have hts := ht.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  let f := t ≫ b₀
  have hfc : IsClosedSubgroup f :=
    (show IsSplitSubtorus t from ⟨hts, ht.2.1⟩).comp_of_unipotent_kernel
      (kernelι b₀) hK₀ b₀ le_rfl |>.2
  have hbSurj : Function.Surjective (rationalPoints.map b₀) :=
    rationalPoints.map_surjective_of_surjective b₀
      (Lie.surjective_of_smooth_of_connected b₀ hb₀)
  obtain ⟨U, r, hr, _, _, hU, _, hfac⟩ := solvableUnipotentFactorization k P₀ hsolv T t ht
  let : IsAffineHom U.X.hom := hr.isAffineHom
  have hfSurj : Function.Surjective (rationalPoints.map f) := by
    intro x
    obtain ⟨y, hy⟩ := hbSurj x
    obtain ⟨u, z, huz⟩ := hfac y
    have hzero : rationalPoints.map (r ≫ b₀) u = 1 :=
      hU.comp_eq_one_of_isSplitTorus hi.1 (r ≫ b₀) _ u
    have he := congrArg (fun w : rationalPoints P₀ => rationalPoints.map b₀ w) huz
    change rationalPoints.map b₀ (rationalPoints.map r u * rationalPoints.map t z) =
      rationalPoints.map b₀ y at he
    rw [map_mul, ← rationalPoints_map_comp_apply_aux r b₀,
      ← rationalPoints_map_comp_apply_aux t b₀,
      hzero, one_mul, hy] at he
    exact ⟨z, he⟩
  have hfIso : IsIso f := hts.isIso_of_mono_of_rationalPoints_surjective hi.1 f
    (by let : IsClosedImmersion f.hom.hom.left := hfc; exact Over.mono_of_mono_left _) hfSurj
  let e := asIso f
  refine ⟨e.inv ≫ t ≫ a₀, (ht.2.1.comp ha₀).iso_comp e.symm, ?_⟩
  rw [Category.assoc, Category.assoc, hab₀, ← Category.assoc t b₀ i]
  exact e.inv_hom_id_assoc i

end Langlands.GroupScheme
