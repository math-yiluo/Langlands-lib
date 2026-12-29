import Langlands.Ngo.Hitchin.FixedTorusTangent
import Langlands.Ngo.Hitchin.FixedTorusCoinvariantsProof
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The finite fixed subgroup and its infinitesimal points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w d
open CategoryTheory AlgebraicGeometry Representation
open Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin
namespace FixedTorusTangent
open PowerCoordinates

variable {k : Type u} [Field k] {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N]
  (b : Module.Basis I ℤ N) {G : Type d} [Group G] [Fintype G] (ρ : Representation ℤ G N)

private theorem finite_subgroup {H T : CommGroupScheme (Spec (.of k))}
    (hT : IsSplitTorus T.toGrp) (i : H ⟶ T)
    (hi : IsClosedImmersion (CommGroupScheme.groupHom i).hom.hom.left)
    (n : ℕ) (hn : 0 < n) (hk : n • 𝟙 H = 0) : IsFinite H.X.hom := by
  have hm : RelativeMultiplicativeType.IsMultiplicativeType T.toGrp :=
    .of_isDiagonalizable hT.isRelativeDiagonalizable
  let m := multiplication T.toGrp (n : ℤ)
  have hf : IsFinite (GroupScheme.kernel m).X.hom := hm.torsion_isFinite n hn
  let j := (CommGroupScheme.groupHom i).hom.hom.left
  have hz : i ≫ (n • 𝟙 T) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
    simpa only [Preadditive.nsmul_comp, Category.id_comp, Limits.zero_comp] using
      congrArg (fun f => f ≫ i) hk
  have hw : j ≫ m.hom.hom.left = H.X.hom ≫ η[T.X].left := by
    dsimp only [m]
    rw [← AbelianScheme.SplitSemiabelianMultiplication.groupHom_nsmul_id]
    exact congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom.left) hz
  let P := kernel_isPullback_scheme m
  let l := P.lift j H.X.hom hw
  have hcomp : IsClosedImmersion (l ≫ (kernelι m).hom.hom.left) := by
    rw [show l ≫ (kernelι m).hom.hom.left = j from P.lift_fst _ _ _]
    exact hi
  have hl : IsClosedImmersion l := IsClosedImmersion.of_comp _ (kernelι m).hom.hom.left
  rw [← show l ≫ (GroupScheme.kernel m).X.hom = H.X.hom from P.lift_snd _ _ _]
  infer_instance

private theorem finite (k : Type u) [Field k] (h : Finite ρ.Coinvariants) :
    IsFinite (fixedTorus k b ρ).X.hom := by
  let D := canonical (Gm (Spec (.of k))) I
  let C := canonical (power (Gm (Spec (.of k))) I) G
  let a := D.matrixAction b ρ 1
  apply finite_subgroup (T := power (Gm (Spec (.of k))) I)
    ⟨Shrink.{u} I, inferInstance, ⟨Iso.refl _⟩⟩ (C.fixedInclusion a) ?_
    (Fintype.card G) Fintype.card_pos (fixedTorusCoinvariants k b ρ h).1
  exact kernelι_isClosedImmersion (CommGroupScheme.groupHom (C.coboundary a))

private abbrev tuples (R : CommRingCat.{u}) :=
  matrixFixedTuples b ρ (fun _ => MonoidHom.id Rˣ)

private def affine {R : CommRingCat.{u}} (f : Spec R ⟶ Spec (.of k)) :
    (Over.mk f ⟶ (fixedTorus k b ρ).X) ≃* tuples b ρ R :=
  ((canonical (Gm (Spec (.of k))) I).fixedPointsEquiv b
    (canonical (power (Gm (Spec (.of k))) I) G) ρ 1 (Over.mk f)).trans
    (matrixFixedTuplesCongr b ρ (Gm.affinePointsEquiv f) (fun _ y => by
      change Gm.affinePointsEquiv f (y ≫ 𝟙 _) = Gm.affinePointsEquiv f y
      rw [Category.comp_id]))

private theorem affine_natural {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (f : Spec R ⟶ Spec (.of k)) (x : Over.mk f ⟶ (fixedTorus k b ρ).X) (j : I) :
    (affine b ρ (Spec.map φ ≫ f) (Gm.affineMap φ f ≫ x)).1 j =
      Units.map φ.hom.toMonoidHom ((affine b ρ f x).1 j) := by
  let D := canonical (Gm (Spec (.of k))) I
  let C := canonical (power (Gm (Spec (.of k))) I) G
  change Gm.affinePointsEquiv _ ((D.fixedPointsEquiv b C ρ 1 _ (Gm.affineMap φ f ≫ x)).1 j) =
    Units.map _ (Gm.affinePointsEquiv f ((D.fixedPointsEquiv b C ρ 1 _ x).1 j))
  rw [fixedPointsEquiv_comp, Gm.affinePointsEquiv_naturality]

private theorem nilpotent {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (h : RingHom.ker φ.hom ^ 2 = ⊥) : IsNilpotent (Spec.map φ).ker := by
  refine ⟨2, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  change ((Spec.map φ).ker.ideal ⟨⊤, isAffineOpen_top _⟩) ^ 2 = ⊥
  rw [Scheme.Hom.ker_apply]
  change RingHom.ker (Spec.map φ).appTop.hom ^ 2 = ⊥
  have hleg : (Spec.map φ).appTop =
      (Scheme.ΓSpecIso R).hom ≫ φ ≫ (Scheme.ΓSpecIso S).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
  rw [hleg]
  change RingHom.ker ((Scheme.ΓSpecIso S).inv.hom.comp
    (φ.hom.comp (Scheme.ΓSpecIso R).hom.hom)) ^ 2 = ⊥
  rw [RingHom.ker_comp_of_injective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).inv).1,
    ← RingHom.comap_ker]
  change (Ideal.comap (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
    (RingHom.ker φ.hom)) ^ 2 = ⊥
  rw [← Ideal.map_symm, ← Ideal.map_pow, h, Ideal.map_bot]

private theorem trivial_of_unramified (hu : FormallyUnramified (fixedTorus k b ρ).X.hom)
    {R S : CommRingCat.{u}} (φ : R ⟶ S) (hs : Function.Surjective φ)
    (h : RingHom.ker φ.hom ^ 2 = ⊥) (f : Spec R ⟶ Spec (.of k))
    (y : tuples b ρ R) (hy : ∀ j, Units.map φ.hom.toMonoidHom (y.1 j) = 1) : y = 1 := by
  have hi : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hs
  let x := (affine b ρ f).symm y
  have he : Gm.affineMap φ f ≫ x = Gm.affineMap φ f ≫ (1 : Over.mk f ⟶ (fixedTorus k b ρ).X) := by
    apply (affine b ρ _).injective
    apply Subtype.ext
    funext j
    rw [affine_natural, affine_natural, map_one]
    simp only [x, MulEquiv.apply_symm_apply, hy, OneMemClass.coe_one, Pi.one_apply, map_one]
  have hx : x = 1 := by
    apply Over.OverMorphism.ext
    exact FormallyUnramified.hom_ext (Spec.map φ) (nilpotent φ h) _
      (congrArg (fun z => z.left) he) (x.w.trans (Over.w _).symm)
  exact (MulEquiv.apply_symm_apply (affine b ρ f) y).symm.trans
    ((congrArg (affine b ρ f) hx).trans (map_one _))

private def firstOrder (a : k) : (DualNumber k)ˣ where
  val := ⟨1, a⟩
  inv := ⟨1, -a⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def firstOrderHom (k : Type u) [Field k] : k →+ Additive (DualNumber k)ˣ where
  toFun a := Additive.ofMul (firstOrder a)
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    ext <;> simp [firstOrder]
  map_add' x y := by
    apply Additive.toMul.injective
    apply Units.ext
    ext <;> simp [firstOrder, add_comm]

private theorem no_fixed (hu : FormallyUnramified (fixedTorus k b ρ).X.hom)
    (x : I → k) (hx : ∀ g j, ∑ i, b.repr (ρ g (b i)) j • x i = x j) : x = 0 := by
  let φ : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  let y : tuples b ρ (.of (DualNumber k)) :=
    ⟨fun i => firstOrder (x i), fun g j => by
      change (∏ i, firstOrder (x i) ^ b.repr (ρ g (b i)) j) =
        firstOrder (x j)
      have t := congrArg Additive.toMul
        (congrArg (firstOrderHom k) (hx g j))
      rw [map_sum] at t
      simp only [map_zsmul, toMul_sum, toMul_zsmul] at t
      exact t⟩
  have he := trivial_of_unramified b ρ hu φ TrivSqZeroExt.fst_surjective
    (TrivSqZeroExt.kerIdeal_sq k k) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    y (fun _ => Units.ext rfl)
  funext j
  exact congrArg (fun r : (DualNumber k)ˣ => (r : DualNumber k).snd)
    (congrFun (congrArg Subtype.val he) j)

private def linearize {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (h : RingHom.ker φ.hom ^ 2 = ⊥) :
    (Units.map φ.hom.toMonoidHom).ker →* Multiplicative R where
  toFun x := Multiplicative.ofAdd ((x.1 : R) - 1)
  map_one' := congrArg _ (sub_self (1 : R))
  map_mul' x y := by
    have hmem (u : (Units.map φ.hom.toMonoidHom).ker) : (u.1 : R) - 1 ∈ RingHom.ker φ.hom := by
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      exact congrArg Units.val (MonoidHom.mem_ker.mp u.2)
    have hz := Ideal.mul_mem_mul (hmem x) (hmem y)
    rw [← pow_two, h, Ideal.mem_bot] at hz
    apply Multiplicative.toAdd.injective
    change (x.1 : R) * (y.1 : R) - 1 = ((x.1 : R) - 1) + ((y.1 : R) - 1)
    linear_combination hz

omit [Fintype G] in
private theorem trivial_of_no_fixed
    (hu : ∀ x : I → k, (∀ g j, ∑ i, b.repr (ρ g (b i)) j • x i = x j) → x = 0)
    {R S : CommRingCat.{u}} [Algebra k R] (φ : R ⟶ S) (h : RingHom.ker φ.hom ^ 2 = ⊥)
    (y : tuples b ρ R) (hy : ∀ j, Units.map φ.hom.toMonoidHom (y.1 j) = 1) : y = 1 := by
  let z : I → (Units.map φ.hom.toMonoidHom).ker := fun j => ⟨y.1 j, hy j⟩
  have hz (g : G) (j : I) : ∏ i, z i ^ b.repr (ρ g (b i)) j = z j := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_finsetProd]
    simp only [Subgroup.coe_zpow]
    exact y.2 g j
  let v := fun j => (linearize φ h (z j)).toAdd
  have hv (g : G) (j : I) : ∑ i, b.repr (ρ g (b i)) j • v i = v j := by
    have t := congrArg Multiplicative.toAdd (congrArg (linearize φ h) (hz g j))
    simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow] at t
    exact t
  apply Subtype.ext
  funext j
  apply Units.ext
  change (y.1 j : R) = 1
  apply sub_eq_zero.mp
  change v j = 0
  by_contra hj
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hj
  apply hf
  exact congrFun (hu (fun i => f (v i)) fun g l => by
    simpa only [map_sum, map_zsmul] using congrArg f (hv g l)) j

private theorem unramified
    (hu : ∀ x : I → k, (∀ g j, ∑ i, b.repr (ρ g (b i)) j • x i = x j) → x = 0) :
    FormallyUnramified (fixedTorus k b ρ).X.hom := by
  apply FormallyUnramified.of_hom_ext
  intro R S φ _ h x y hxy hbase
  let f := x ≫ (fixedTorus k b ρ).X.hom
  let : Algebra k R := (Spec.preimage f).hom.toAlgebra
  let X : Over.mk f ⟶ (fixedTorus k b ρ).X := Over.homMk x rfl
  let Y : Over.mk f ⟶ (fixedTorus k b ρ).X := Over.homMk y hbase.symm
  have e : Gm.affineMap φ f ≫ X = Gm.affineMap φ f ≫ Y := Over.OverMorphism.ext hxy
  have eq : affine b ρ f X / affine b ρ f Y = 1 := by
    apply trivial_of_no_fixed b ρ hu φ h
    intro j
    change Units.map φ.hom.toMonoidHom ((affine b ρ f X).1 j / (affine b ρ f Y).1 j) = 1
    rw [map_div, ← affine_natural, ← affine_natural, e]
    exact div_eq_one.mpr rfl
  exact congrArg (fun z => z.left) ((affine b ρ f).injective (div_eq_one.mp eq))

end FixedTorusTangent

open FixedTorusTangent in
theorem fixedTorusTangent : FixedTorusTangentStatement.{u,v,w,d} := by
  intro k _ I _ N _ b G _ _ ρ
  exact ⟨FixedTorusTangent.finite b ρ k, no_fixed b ρ, unramified b ρ⟩

end Langlands.Ngo.Hitchin
