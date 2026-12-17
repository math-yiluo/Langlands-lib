import Langlands.Ngo.CameralRootCondition
import Langlands.Ngo.ToralGrading
import Langlands.GroupScheme.AffineWeilTorusAdjunction

/-! # Reflection loci and the regular restriction of the root subgroup -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {A : Test k P} {L : Type u} [Field L]

/-- The toral coordinate of a point on the cameral cover of a test. -/
def toralPoint (x : coverRing k P A →+* L) : toralAlgebra k X →+* L :=
  x.comp Algebra.TensorProduct.includeLeftRingHom

theorem toralPoint_base (x : coverRing k P A →+* L) (r : toralInvariants k P) :
    toralPoint x r.val = x (Algebra.TensorProduct.includeRight
      (algebraMap (toralInvariants k P) A r)) := by
  exact congrArg x (DFunLike.congr_fun
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
      (R := toralInvariants k P) (A := toralAlgebra k X) (B := A)) r)

theorem ReflectionFixed.neg {x : coverRing k P A →+* L} {i : ι} (hi : ReflectionFixed x i) :
    -toralPoint x (toralLinear k (P.root i)) = toralPoint x (toralLinear k (P.root i)) := by
  let w := RootPairing.weylGroup.ofIdx P i
  let r := toralLinear k (P.root i)
  have hr : toralAction k P w r = -r := by
    rw [show r = toralLinear k (P.root i) from rfl, toralAction_linear]
    change toralLinear k (P.reflection i (P.root i)) = _
    simp only [P.reflection_apply_self, toralLinear, TensorProduct.tmul_neg, map_neg]
  have h := hi (r ⊗ₜ[toralInvariants k P] (1 : A))
  change toralPoint x (toralAction k P w r) = toralPoint x r at h
  rw [hr, map_neg] at h
  exact h

theorem reflectionFixed_of_vanish {x : coverRing k P A →+* L} {i : ι}
    (h : toralPoint x (toralLinear k (P.root i)) = 0) : ReflectionFixed x i := by
  let w := RootPairing.weylGroup.ofIdx P i
  let : Algebra k L := ((toralPoint x).comp (algebraMap k (toralAlgebra k X))).toAlgebra
  let q : toralAlgebra k X →ₐ[k] L := { toralPoint x with commutes' := fun _ => rfl }
  have he : q.comp (toralAction k P w) = q := by
    apply toralAlgHom_ext
    intro y
    rw [AlgHom.comp_apply, toralAction_linear]
    change q (toralLinearMap k X (P.reflection i y)) = q (toralLinearMap k X y)
    rw [RootPairing.reflection_apply, map_sub, map_zsmul, map_sub, map_zsmul,
      show q (toralLinearMap k X (P.root i)) = 0 from h, smul_zero, sub_zero]
  intro t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul a c =>
    have hm (b : toralAlgebra k X) :
        x (b ⊗ₜ[toralInvariants k P] c) =
          q b * x ((1 : toralAlgebra k X) ⊗ₜ[toralInvariants k P] c) := by
      change _ = x (b ⊗ₜ[toralInvariants k P] (1 : A)) * _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change x (toralAction k P w a ⊗ₜ[toralInvariants k P] c) = _
    rw [hm, hm a, ← AlgHom.comp_apply, he]

variable [Finite ι] {b : P.Base}

theorem ReflectionFixed.vanish (hg : GoodCharacteristic k b)
    {x : coverRing k P A →+* L} {i : ι} (hi : ReflectionFixed x i) :
    toralPoint x (toralLinear k (P.root i)) = 0 := by
  let f := (toralPoint x).comp (algebraMap k (toralAlgebra k X))
  have h2 : (2 : L) ≠ 0 := by simpa only [map_ofNat, map_zero] using f.injective.ne (hg.two_ne_zero i)
  apply (mul_eq_zero.mp (_ : (2 : L) * toralPoint x (toralLinear k (P.root i)) = 0)).resolve_left h2
  rw [two_mul]
  exact neg_eq_iff_add_eq_zero.mp hi.neg

theorem reflectionFixed_iff (hg : GoodCharacteristic k b) (x : coverRing k P A →+* L) (i : ι) :
    ReflectionFixed x i ↔ toralPoint x (toralLinear k (P.root i)) = 0 :=
  ⟨fun hi => hi.vanish hg, reflectionFixed_of_vanish⟩

theorem ReflectionFixed.discriminant_zero (hg : GoodCharacteristic k b)
    {x : coverRing k P A →+* L} {i : ι} (hi : ReflectionFixed x i) :
    toralPoint x (rootDiscriminant k P).val = 0 := by
  let := Fintype.ofFinite ι
  rw [rootDiscriminant_val, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hi.vanish hg)

theorem mem_rootPoints_of_unit (hg : GoodCharacteristic k b)
    (hu : IsUnit (algebraMap (toralInvariants k P) A (rootDiscriminant k P)))
    (a : fixedPoints k P A) : a ∈ rootPoints k P A := by
  intro L _ _ x i hi
  have h := hi.discriminant_zero hg
  rw [toralPoint_base] at h
  exact False.elim ((hu.map (x.comp (Algebra.TensorProduct.includeRight
    (R := toralInvariants k P) (A := toralAlgebra k X) (B := A)).toRingHom)).ne_zero h)

/-- The reflection conditions disappear on the whole category over a test
algebra where the discriminant is invertible. -/
theorem isIso_inclusion (hg : GoodCharacteristic k b)
    (F : Type u) [CommRing F] [Algebra (toralInvariants k P) F]
    (hu : IsUnit (algebraMap (toralInvariants k P) F (rootDiscriminant k P))) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (toralInvariants k P) F)
      (inclusion k P)) := by
  let t := Functor.whiskerLeft (AffineWeil.restrictScalars (toralInvariants k P) F) (inclusion k P)
  have (C : CommAlgCat.{u} (CommRingCat.of F)) : IsIso (t.app C) := by
    let A := (AffineWeil.restrictScalars (toralInvariants k P) F).obj C
    have h : IsUnit (algebraMap (toralInvariants k P) A (rootDiscriminant k P)) :=
      hu.map (algebraMap F C)
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (rootPoints k P A).subtype
    exact ⟨Subtype.val_injective, fun a => ⟨⟨a, mem_rootPoints_of_unit hg h a⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app t

end Langlands.Ngo.Cameral
