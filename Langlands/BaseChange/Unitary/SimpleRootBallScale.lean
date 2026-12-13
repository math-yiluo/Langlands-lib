import Langlands.GroupScheme.Rational.CyclicRootFunctorComparisonProof
import Langlands.GroupScheme.Rational.QuotientActionComparisonProof
import Langlands.GroupScheme.Rational.CharacterFpqcProof
import Langlands.GroupScheme.SubgroupFunctor.QuotientNormality
import Langlands.GroupScheme.Rational.StandardLeviRootTransport

/-! # Scaling on a root ray by a field unit -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Base

variable {B : Scheme.{u}} {S : CommGroupScheme B} {H : GroupScheme B}
  (j : S.toGrp ⟶ H) (a : characterLattice S) {X : Over B} (v : X ⟶ (Gm B).X)

/-- Conjugation by a torus element with a specified value of the character,
expressed on all test schemes admitting such a lift. -/
def Scaled (x y : X ⟶ H.X) : Prop :=
  ∀ (V : Over B) (f : V ⟶ X) (s : V ⟶ S.X), f ≫ v = s ≫ (CommGroupScheme.groupHom a).hom.hom →
    f ≫ y = (s ≫ j.hom.hom) * (f ≫ x) * (s ≫ j.hom.hom)⁻¹

theorem scaled_of_extension {x : X ⟶ H.X} {e : X ⊗ AffineLine.scheme B ⟶ H.X}
    (he : IsOrbitExtension j a x e) :
    Scaled j a v x (CartesianMonoidalCategory.lift (𝟙 X) (v ≫ AffineLine.unitInclusion B) ≫ e) := by
  intro V f s hs
  rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc f, hs, Category.assoc]
  rw [← AutomorphicAction.conjugation_act, ← lift_orbit, ← he, lift_whiskerLeft_assoc]

theorem Scaled.mul {x x' y y' : X ⟶ H.X} (h : Scaled j a v x y) (h' : Scaled j a v x' y') :
    Scaled j a v (x * x') (y * y') := by
  intro V f s hs
  rw [MonObj.comp_mul, MonObj.comp_mul, h V f s hs, h' V f s hs]
  group

theorem scaled_one : Scaled j a v 1 1 := by
  intro V f s hs
  simp

end Base

section Field

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} (hS : IsSplitTorus S.toGrp)
    (j : S.toGrp ⟶ H) (a : characterLattice S) (ha : a ≠ 0)
    (v : rationalPoints (Gm (Spec (CommRingCat.of k))).toGrp)

include hS ha in
theorem Scaled.unique {x y z : rationalPoints H} (h : Scaled j a v x y)
    (h' : Scaled j a v x z) : y = z := by
  obtain ⟨_, _, _⟩ := characterFpqc k S hS a ha
  apply AutomorphicAction.hom_ext_of_local_quotient_lift (CommGroupScheme.groupHom a) v
  intro V f s hs
  rw [h V f s hs, h' V f s hs]

variable [IsAffineHom H.X.hom] [Smooth H.X.hom]

local notation "U" => SubgroupFunctor.carrier (subgroup j a) (Over.mk (𝟙 _))

include hS ha in
theorem Scaled.mem {x y : rationalPoints H} (hx : x ∈ U) (hy : Scaled j a v x y) :
    y ∈ U := by
  obtain ⟨_, _, _⟩ := characterFpqc k S hS a ha
  obtain ⟨P, i, hi, _⟩ := subgroup_isSmoothConnectedClosed_of_ne_zero hS j a ha
  have : Mono i.hom.hom := hi.1
  rw [← hi.2]
  apply SubgroupFunctor.mem_range_of_local_quotient_lift (CommGroupScheme.groupHom a) i v
  intro V f s hs
  rw [hi.2, hy V f s hs, ← AutomorphicAction.conjugation_act]
  exact subgroup_isStable j a V s _ ((subgroup j a).comp_mem f hx)

include hS ha in
/-- The descended scale map on the root group, for the full character even
when it is divisible in the lattice. -/
theorem exists_scale : ∃ s : U →* U, ∀ x : U, Scaled j a v x (s x) := by
  have hex : ∀ x : U, ∃ y : U, Scaled j a v x y := by
    rintro ⟨x, e, he, he0⟩
    have h := scaled_of_extension j a v he
    exact ⟨⟨_, Scaled.mem hS j a ha v ⟨e, he, he0⟩ h⟩, h⟩
  choose f hf using hex
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · apply Subtype.ext
    exact Scaled.unique hS j a ha v (hf 1) (scaled_one j a v)
  · intro x y
    apply Subtype.ext
    exact Scaled.unique hS j a ha v (hf (x * y)) (Scaled.mul j a v (hf x) (hf y))

end Field

section Square

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of k))} (j : S.toGrp ⟶ H)
    (a : characterLattice S) (ν : cocharacterLattice S) (hν : latticePairing S a ν = 2)
    (v : rationalPoints (Gm (Spec (CommRingCat.of k))).toGrp)

/-- Evaluate a cocharacter of the split torus in the ambient group. -/
abbrev atPoint {V : Over (Spec (CommRingCat.of k))} (r : V ⟶ (Gm _).X) : V ⟶ H.X :=
  (r ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫ j.hom.hom

theorem square_ext {x y : rationalPoints H}
    (h : ∀ (V : Over (Spec (CommRingCat.of k))) (f : V ⟶ Over.mk (𝟙 _))
      (r : V ⟶ (Gm _).X), f ≫ v = r * r → f ≫ x = f ≫ y) : x = y := by
  have h2 : Gm.powerHom (Spec (CommRingCat.of k)) 2 ≠ 0 := by
    intro he
    exact (by decide : (2 : ℤ) ≠ 0) ((Gm.powerHom_injective k) (he.trans (map_zero _).symm))
  obtain ⟨_, _, _⟩ := characterFpqc k _ isSplitTorus_gm _ h2
  apply AutomorphicAction.hom_ext_of_local_quotient_lift
    (CommGroupScheme.groupHom (Gm.powerHom _ 2)) v
  intro V f r hr
  apply h V f r
  rw [hr, Gm.powerHom_apply, two_zsmul, comp_groupHom_add]
  change (r ≫ 𝟙 _) * (r ≫ 𝟙 _) = _
  simp

include hν in
theorem point_pairing_two {V : Over (Spec (CommRingCat.of k))} (r : V ⟶ (Gm _).X) :
    (r ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫ (CommGroupScheme.groupHom a).hom.hom =
      r * r := by
  have he : ν ≫ a = (2 : ℤ) • 𝟙 _ := by
    rw [← hν]; exact eq_gmEndEquiv_zsmul k (ν ≫ a)
  rw [Category.assoc]
  change r ≫ (CommGroupScheme.groupHom (ν ≫ a)).hom.hom = _
  rw [he, two_zsmul, comp_groupHom_add]
  change (r ≫ 𝟙 _) * (r ≫ 𝟙 _) = _
  simp

include hν in
theorem scaled_inverse_on_square {x y : rationalPoints H} (hy : Scaled j a v⁻¹ x y)
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ Over.mk (𝟙 _)) (r : V ⟶ (Gm _).X)
    (hr : f ≫ v = r * r) :
    f ≫ y = (atPoint j ν r)⁻¹ * (f ≫ x) * atPoint j ν r := by
  rw [hy V f (r ≫ (CommGroupScheme.groupHom ν).hom.hom)⁻¹ (by
    rw [GrpObj.comp_inv, GrpObj.inv_comp, point_pairing_two a ν hν, hr]),
    GrpObj.inv_comp, inv_inv]

include hν in
theorem scaled_negative_on_square {x y : rationalPoints H} (hy : Scaled j (-a) v x y)
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ Over.mk (𝟙 _)) (r : V ⟶ (Gm _).X)
    (hr : f ≫ v = r * r) :
    f ≫ y = (atPoint j ν r)⁻¹ * (f ≫ x) * atPoint j ν r := by
  rw [hy V f (r ≫ (CommGroupScheme.groupHom ν).hom.hom)⁻¹ (by
    rw [← neg_one_zsmul, comp_groupHom_zsmul, zpow_neg_one, GrpObj.inv_comp,
      inv_inv, point_pairing_two a ν hν, hr]), GrpObj.inv_comp, inv_inv]

include hν in
theorem scaled_step {x y z : rationalPoints H} (hy : Scaled j a v⁻¹ x y)
    (hz : Scaled j a v x z) : atPoint j ν v * y * (atPoint j ν v)⁻¹ = z := by
  apply square_ext v
  intro V f r hr
  have he : f ≫ atPoint j ν v = atPoint j ν r * atPoint j ν r := by
    unfold atPoint
    rw [← Category.assoc, ← Category.assoc, hr, MonObj.mul_comp, MonObj.mul_comp]
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, he,
    scaled_inverse_on_square j a ν hν v hy f r hr,
    hz V f (r ≫ (CommGroupScheme.groupHom ν).hom.hom) (hr.trans (point_pairing_two a ν hν r).symm)]
  unfold atPoint
  group

theorem normalizer_conj_square (w : normalizerPoints j) (c : cocharacterLattice S)
    (hw : cocharacterAut (normalizingAut j w⁻¹) ν = ν - (2 : ℤ) • c)
    {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ Over.mk (𝟙 _)) (r : V ⟶ (Gm _).X)
    (hr : f ≫ v = r * r) :
    (atPoint j ν r)⁻¹ * (f ≫ w.val) * atPoint j ν r = (f ≫ w.val) * (f ≫ atPoint j c v) := by
  have hw' := groupHom_cocharacterAut_comp j w⁻¹ ν
  rw [hw] at hw'
  have he := congrArg (fun z => r ≫ z.hom.hom) hw'
  simp only [Grp.comp_hom_hom, ← Category.assoc] at he
  have hleft : r ≫ (CommGroupScheme.groupHom (ν - (2 : ℤ) • c)).hom.hom ≫ j.hom.hom =
      atPoint j ν r * (f ≫ atPoint j c v)⁻¹ := by
    unfold atPoint
    rw [← Category.assoc, sub_eq_add_neg, ← neg_one_zsmul, comp_groupHom_add,
      comp_groupHom_zsmul, zpow_neg_one, two_zsmul, comp_groupHom_add, MonObj.mul_comp,
      GrpObj.inv_comp, ← Category.assoc f, ← Category.assoc f, hr, MonObj.mul_comp, MonObj.mul_comp, MonObj.mul_comp]
  rw [← Category.assoc] at hleft
  have hconst : H.constantPoint (w⁻¹).val V = f ≫ (w⁻¹).val := by
    simpa only [constantPoint_self] using (H.constantPoint_naturality (w⁻¹).val f).symm
  rw [hleft, H.comp_innerIso_hom, hconst, Subgroup.coe_inv, GrpObj.comp_inv, inv_inv] at he
  change atPoint j ν r * (f ≫ atPoint j c v)⁻¹ =
    (f ≫ w.val)⁻¹ * atPoint j ν r * (f ≫ w.val) at he
  apply mul_left_cancel (a := (f ≫ w.val)⁻¹)
  rw [inv_mul_cancel_left, ← mul_assoc, ← mul_assoc,
    show (f ≫ w.val)⁻¹ * (atPoint j ν r)⁻¹ * (f ≫ w.val) =
      ((f ≫ w.val)⁻¹ * atPoint j ν r * (f ≫ w.val))⁻¹ by group, ← he]
  group

include hν in
/-- Conjugate the three factors after the square cover. The cocharacter
difference on the normalizer is twice `c`, so the product descends to `c(v)`. -/
theorem scaled_pair (w : normalizerPoints j) (c : cocharacterLattice S)
    (hw : cocharacterAut (normalizingAut j w⁻¹) ν = ν - (2 : ℤ) • c)
    {x y p q p' q' : rationalPoints H} (he : p * x * q = w.val)
    (hy : Scaled j a v⁻¹ x y) (hp : Scaled j (-a) v p p') (hq : Scaled j (-a) v q q') :
    p' * y * q' = w.val * atPoint j c v := by
  apply square_ext v
  intro V f r hr
  rw [MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul,
    scaled_inverse_on_square j a ν hν v hy f r hr,
    scaled_negative_on_square j a ν hν v hp f r hr,
    scaled_negative_on_square j a ν hν v hq f r hr,
    ← normalizer_conj_square j ν v w c hw f r hr, ← he,
    MonObj.comp_mul, MonObj.comp_mul]
  group

end Square

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
