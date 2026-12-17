import Langlands.Ngo.KostantCoordinates
import Langlands.Ngo.ToralTangentProof
import Langlands.GroupScheme.AffineGmAction
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Reductive.UnitPowerFppfCover

/-! # Dilation of the characteristic map and the Kostant slice -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.GmCoordinateAction
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}


namespace KostantCoordinateDilation

set_option maxHeartbeats 1500000 in
/-- Vanishing on toral tangents detects invariant functions with an additional
unit variable. Work coefficient by coefficient in that variable. -/
private theorem invariant_zero (hχ : IsCharacteristicMap p χ)
    (F : ∀ C : CommAlgCat.{u} (CommRingCat.of k), Cˣ → Additive (lieKernel G C) → C)
    (hn : ∀ (C D : CommAlgCat.{u} (CommRingCat.of k)) (f : C ⟶ D) t x,
      f.hom (F C t x) = F D (Units.map f.hom.toRingHom.toMonoidHom t)
        (lieKernelMapLinear G f.hom x))
    (hi : ∀ (C : CommAlgCat.{u} (CommRingCat.of k)) t (g : Lie.AffinePoints G C) x, F C t (adjoint G C g x) = F C t x)
    (ht : ∀ (C : CommAlgCat.{u} (CommRingCat.of k)) t (ξ : lieKernel p.torus.toGrp C),
      F C t (Additive.ofMul (Lie.targetMap p.inclusion C ξ)) = 0)
    (C : CommAlgCat.{u} (CommRingCat.of k)) (t : Cˣ) (x : Additive (lieKernel G C)) : F C t x = 0 := by
  let B : CommAlgCat.{u} (CommRingCat.of k) := CommAlgCat.of _ (Lie.functionAlgebra G)
  let z := (Lie.evaluation G (laurentAlgebra B)).symm (constant B).hom
  let q : LaurentPolynomial B := F _ (universal B) z
  have spec (D : CommAlgCat.{u} (CommRingCat.of k)) (f : B ⟶ D) (u : Dˣ) :
      (evaluate f u).hom q = F D u ((Lie.evaluation G D).symm f.hom) := by
    unfold q
    rw [hn, map_evaluate_universal]
    congr 1
    apply (Lie.evaluation G D).injective
    rw [Equiv.apply_symm_apply]
    change Lie.evaluation G D (Additive.ofMul (lieKernelMap G (evaluate f u).hom z.toMul)) = _
    rw [Lie.evaluation_naturality, show Lie.evaluation G _ z = _ from
      (Lie.evaluation G _).apply_symm_apply (constant B).hom]
    exact congrArg CommAlgCat.Hom.hom (constant_evaluate f u)
  have coeff (D : CommAlgCat.{u} (CommRingCat.of k)) (y : Additive (lieKernel G D)) (n : ℤ) :
      Lie.evaluation G D y (q.coeff n) =
        (F _ (universal D) (lieKernelMapLinear G (constant D).hom y) : LaurentPolynomial D).coeff n := by
    let f : B ⟶ D := CommAlgCat.ofHom (Lie.evaluation G D y)
    change f.hom (q.coeff n) = _
    rw [← coefficientMap_coeff, coefficientMap, spec]
    have h : (Lie.evaluation G (laurentAlgebra D)).symm (f ≫ constant D).hom =
        lieKernelMapLinear G (constant D).hom y := by
      apply (Lie.evaluation G (laurentAlgebra D)).symm_apply_eq.mpr
      exact (Lie.evaluation_naturality G (constant D).hom y).symm
    rw [h]
  have hq : q = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    ext1 n
    have hinv : q.coeff n ∈ adjointInvariants G := by
      intro A _ _ g y
      rw [coeff (CommAlgCat.of _ A), coeff (CommAlgCat.of _ A), adjoint_naturality, hi]
    let a : adjointInvariants G := ⟨_, hinv⟩
    obtain ⟨e, ⟨r, hr, he⟩, _⟩ := hχ
    let T : CommAlgCat.{u} (CommRingCat.of k) := CommAlgCat.of _ (toralAlgebra k (characterLattice p.torus))
    obtain ⟨E, hE, _⟩ := toralTangent k _ p.isSplitTorus
    obtain ⟨ξ, hξ⟩ := (E T).surjective (AlgHom.id k T)
    have htan := hE T ξ
    rw [hξ] at htan
    have hz : e a = 0 := by
      apply Subtype.ext
      rw [he]
      change ((AlgHom.id k T).comp r) (q.coeff n) = (0 : T)
      rw [hr T ξ _ htan, coeff T]
      change (F _ _ (Additive.ofMul (lieKernelMap G (constant T).hom
        (Lie.targetMap p.inclusion T ξ))) : LaurentPolynomial T).coeff n = 0
      rw [lieKernelMap_target, ht]
      rfl
    exact congrArg Subtype.val (e.injective (hz.trans (map_zero e).symm))
  have h := spec C (CommAlgCat.ofHom (Lie.evaluation G C x)) t
  change (evaluate _ t).hom q = F C t ((Lie.evaluation G C).symm (Lie.evaluation G C x)) at h
  rw [hq, map_zero, Equiv.symm_apply_apply] at h
  exact h.symm

private theorem pull {C D : CommAlgCat.{u} (CommRingCat.of k)} (f : C ⟶ D)
    (x : (algSpec (CommRingCat.of k)).obj (op C) ⟶ toralBase k p.rootDatum)
    (b : toralInvariants k p.rootDatum) :
    f.hom ((toralBasePoints k p.rootDatum C).symm x b) =
      (toralBasePoints k p.rootDatum D).symm ((algSpec _).map f.op ≫ x) b := by
  obtain ⟨a, rfl⟩ := (toralBasePoints k p.rootDatum C).surjective x
  rw [Equiv.symm_apply_apply, show (algSpec _).map f.op ≫ toralBasePoints k p.rootDatum C a =
    toralBasePoints k p.rootDatum D (f.hom.comp a) from
      ((algSpec _).map_comp f.op (CommAlgCat.ofHom a).op).symm, Equiv.symm_apply_apply]
  rfl

variable {A : Type u} [CommRing A] [Algebra k A]

private theorem toral_smul (a : A) (ξ : lieKernel p.torus.toGrp A)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A} (h : IsToralTangent ξ x) :
    IsToralTangent (lieKernelScale p.torus.toGrp a ξ) (dilateToralPoint a x) := by
  intro c
  rw [dilateToralPoint_linear, h, lieKernelScale_val]
  have hv := SplitCharacterPoint.value_affineMap
    (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of k) a) c ξ.val
  exact (GeneralLinear.DualNumber.epsilonScale_snd a (Lie.characterValue c ξ.val)).symm.trans
    (congrArg TrivSqZeroExt.snd hv.symm)

end KostantCoordinateDilation

open KostantCoordinateDilation

variable {A : Type u} [CommRing A] [Algebra k A]

set_option maxHeartbeats 1500000 in
/-- The given characteristic map intertwines scalar multiplication and the
base action of any compatible toral dilation. -/
theorem IsCharacteristicMap.dilate (hχ : IsCharacteristicMap p χ)
    (δ : ToralDilation k p.rootDatum) (t : Aˣ) (x : Additive (lieKernel G A)) :
    δ.baseAction.act (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) t)
      (Lie.vectorPoints G A x ≫ χ) = Lie.vectorPoints G A (t.val • x) ≫ χ := by
  apply (toralBasePoints k p.rootDatum A).symm.injective
  apply AlgHom.ext
  intro b
  let F := fun (C : CommAlgCat.{u} (CommRingCat.of k)) (u : Cˣ) (y : Additive (lieKernel G C)) =>
    (toralBasePoints k p.rootDatum C).symm
      (δ.baseAction.act (unitPoint (C := C) u) (Lie.vectorPoints G C y ≫ χ)) b -
    (toralBasePoints k p.rootDatum C).symm (Lie.vectorPoints G C (u.val • y) ≫ χ) b
  apply sub_eq_zero.mp
  refine invariant_zero hχ F ?_ ?_ ?_ (CommAlgCat.of _ A) t x
  · intro C D f u y
    have hn (z : Additive (lieKernel G C)) :
        (algSpec (CommRingCat.of k)).map f.op ≫ Lie.vectorPoints G C z =
          Lie.vectorPoints G D (lieKernelMapLinear G f.hom z) :=
      (Lie.vectorPoints_naturality G f.hom z).symm
    unfold F
    rw [map_sub, pull, pull, SchemeAction.naturality, ← unitPoint_map, ← Category.assoc,
      ← Category.assoc, hn, hn, map_smulₛₗ]
    rfl
  · intro C u g y
    unfold F
    rw [hχ.adjoint_eq, ← map_smul, hχ.adjoint_eq]
  · intro C u ξ
    obtain ⟨E, hE, _⟩ := toralTangent k _ p.isSplitTorus
    have hs : u.val • Additive.ofMul (Lie.targetMap p.inclusion C ξ) =
        Additive.ofMul (Lie.targetMap p.inclusion C (lieKernelScale _ u.val ξ)) :=
      congrArg Additive.ofMul (lieKernelScale_target p.inclusion u.val ξ)
    unfold F
    rw [hs, hχ.toral_eq (hE C ξ), hχ.toral_eq (toral_smul u.val ξ (hE C ξ)),
      ← δ.equivariant, show δ.spaceAction.act (unitPoint (C := C) u)
        ((algSpec _).map (CommAlgCat.ofHom (E C ξ)).op) = _ from δ.linear C u (E C ξ), sub_self]

namespace KostantCoordinateDilation

private theorem grade_action {n : ℤ} {x : Additive (lieKernel G k)}
    (hx : x ∈ principalGrade p n) {s t : Aˣ} (hs : s ^ p.positiveScale = t) :
    adjoint G A (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) s ≫
      p.positiveGm.hom.hom) (lieKernelMapLinear G (Algebra.ofId k A) x) =
        (t ^ n : Aˣ).val • lieKernelMapLinear G (Algebra.ofId k A) x := by
  rw [principalGrade_eq_weightSpace_positiveGm] at hx
  rw [mem_weightSpace.mp hx, Lie.characterValue, Gm.powerHom_apply, Gm.comp_zsmul_id,
    map_zpow, unitPoint]
  erw [MulEquiv.apply_symm_apply, zpow_mul, hs]

set_option maxHeartbeats 1200000 in
private theorem vector_scale {t s : Aˣ} (hs : s ^ p.positiveScale = t) (v : KostantTuple p A) :
    adjoint G A (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) s ≫
      p.positiveGm.hom.hom) (t.val • kostantVector p v) = kostantVector p (kostantScale p t v) := by
  have hm : principalMinus p ∈ principalGrade p (-1) := by
    unfold principalMinus
    split
    · next h => exact h.choose_spec.1
    · exact Submodule.zero_mem _
  rw [map_smul, kostantVector, map_add, grade_action hm hs, zpow_neg_one, smul_add,
    smul_smul, Units.mul_inv, one_smul, kostantVector, map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : (kostantBasis p j i).val ∈ principalGrade p j.down.val :=
    (kostantBasis p j i).property.1
  rw [map_smul, grade_action hj hs, zpow_natCast, Units.val_pow_eq_pow_val, smul_smul,
    smul_smul, kostantScale, kostantWeight, pow_succ]
  congr 1
  ac_rfl

private theorem base_cancel {C D : CommAlgCat.{u} (CommRingCat.of k)}
    (f : C ⟶ D) (hf : Function.Injective f.hom)
    {x y : (algSpec (CommRingCat.of k)).obj (op C) ⟶ toralBase k p.rootDatum}
    (h : (algSpec _).map f.op ≫ x = (algSpec _).map f.op ≫ y) : x = y := by
  apply (toralBasePoints k p.rootDatum C).symm.injective
  apply AlgHom.ext
  intro b
  apply hf
  rw [pull, pull, h]

end KostantCoordinateDilation

set_option maxHeartbeats 1500000 in
/-- The characteristic point of the Kostant vector transforms in weight
`j+1` on the summand of principal degree `j`. -/
theorem kostantPoint_dilate (hχ : IsCharacteristicMap p χ) (δ : ToralDilation k p.rootDatum)
    (t : Aˣ) (v : KostantTuple p A) :
    δ.baseAction.act (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) t)
      (kostantPoint p χ v) = kostantPoint p χ (kostantScale p t v) := by
  let d := p.positiveScale.toNat
  have hd : d ≠ 0 := by have := p.positiveScale_pos; unfold d; omega
  let B := UnitPowerExtension.Ring d t
  let f : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  let s := UnitPowerExtension.rootUnit d hd t
  let u := Units.map f.toRingHom.toMonoidHom t
  have hs : s ^ p.positiveScale = u := by
    have he : (d : ℤ) = p.positiveScale := Int.toNat_of_nonneg p.positiveScale_pos.le
    rw [← he, zpow_natCast]
    exact UnitPowerExtension.rootUnit_pow d hd t
  have hf : Function.Injective f := UnitPowerExtension.inclusion_injective d hd t
  let g : CommAlgCat.of (CommRingCat.of k) A ⟶ CommAlgCat.of (CommRingCat.of k) B :=
    CommAlgCat.ofHom f
  apply base_cancel (p := p) g hf
  rw [SchemeAction.naturality, ← unitPoint_map]
  change δ.baseAction.act (unitPoint (C := CommAlgCat.of (CommRingCat.of k) B) u)
    ((algSpec _).map (CommAlgCat.ofHom f).op ≫ kostantPoint p χ v) =
    (algSpec _).map (CommAlgCat.ofHom f).op ≫ kostantPoint p χ (kostantScale p t v)
  have scale : (fun j i => f (kostantScale p t v j i)) =
      kostantScale p u (fun j i => f (v j i)) := by
    funext j i
    rw [kostantScale, map_mul, map_pow]
    rfl
  rw [← kostantPoint_map, ← kostantPoint_map, scale, kostantPoint, hχ.dilate,
    kostantPoint, ← vector_scale hs, hχ.adjoint_eq]

end Langlands.Ngo
