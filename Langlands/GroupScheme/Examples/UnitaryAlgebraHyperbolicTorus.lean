import Langlands.GroupScheme.Examples.UnitaryAlgebraGroupScheme
import Langlands.GroupScheme.Quaternionic.HyperbolicTorus

/-! # A split torus in `SU(B, τ)` from a hyperbolic idempotent -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.UnitaryAlgebra

open Langlands.CentralSimple.UnitaryPoints Langlands.GroupScheme.Quaternionic

section Ring

variable {A : Type*} [Ring A] {e : A}

theorem mul_one_sub_self_of_idempotent (he : e * e = e) : e * (1 - e) = 0 := by
  rw [mul_sub, mul_one, he, sub_self]

theorem one_sub_mul_self_of_idempotent (he : e * e = e) : (1 - e) * e = 0 := by
  rw [sub_mul, one_mul, he, sub_self]

theorem one_sub_mul_one_sub_of_idempotent (he : e * e = e) : (1 - e) * (1 - e) = 1 - e := by
  rw [sub_mul, one_mul, mul_one_sub_self_of_idempotent he, sub_zero]

end Ring

section Points

variable {F : Type u} {B : Type u} [Field F] [Ring B] [Algebra F B] (τ : FirstKindInvolution F B)
  {e : B} (he : e * e = e) (hτe : τ e = 1 - e) (P : Bˣ) (hP : (P : B) * e = (1 - e) * P)
  (R : Type u) [CommRing R] [Algebra F R]

/-- Over every coefficient algebra the value `1 + (t - 1) e + (t⁻¹ - 1)(1 - e)` equals
`t e + t⁻¹ (1 - e)`. -/
theorem idempotentScalingValue_eq_smul (t : Rˣ) :
    FiniteAlgebraUnits.idempotentScalingValue (K := F) e (1 - e) R t =
      (t : R) • ((1 : R) ⊗ₜ[F] e) + ((t⁻¹ : Rˣ) : R) • ((1 : R) ⊗ₜ[F] (1 - e)) := by
  have hone : (1 : R ⊗[F] B) = (1 : R) ⊗ₜ[F] e + (1 : R) ⊗ₜ[F] (1 - e) := by
    rw [← TensorProduct.tmul_add, add_sub_cancel, Algebra.TensorProduct.one_def]
  rw [FiniteAlgebraUnits.idempotentScalingValue, hone]
  module

include he hτe in
/-- The scaling units of `e` and `1 - e` are unitary for `τ`. -/
theorem idempotentScalingValue_mul_baseChange (t : Rˣ) :
    FiniteAlgebraUnits.idempotentScalingValue (K := F) e (1 - e) R t *
        τ.baseChange R (FiniteAlgebraUnits.idempotentScalingValue (K := F) e (1 - e) R t) = 1 := by
  set p : R ⊗[F] B := (1 : R) ⊗ₜ[F] e with hp
  set q : R ⊗[F] B := (1 : R) ⊗ₜ[F] (1 - e) with hq
  have hpp : p * p = p := by
    rw [hp, Algebra.TensorProduct.tmul_mul_tmul, mul_one, he]
  have hqq : q * q = q := by
    rw [hq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_sub_mul_one_sub_of_idempotent he]
  have hpq : p * q = 0 := by
    rw [hp, hq, Algebra.TensorProduct.tmul_mul_tmul, mul_one_sub_self_of_idempotent he,
      TensorProduct.tmul_zero]
  have hqp : q * p = 0 := by
    rw [hp, hq, Algebra.TensorProduct.tmul_mul_tmul, one_sub_mul_self_of_idempotent he,
      TensorProduct.tmul_zero]
  have hτp : τ.baseChange R p = q := by
    rw [hp, FirstKindInvolution.baseChange_tmul, hτe]
  have hτq : τ.baseChange R q = p := by
    rw [hq, FirstKindInvolution.baseChange_tmul, FirstKindInvolution.map_sub,
      FirstKindInvolution.map_one, hτe, sub_sub_cancel]
  have hone : (1 : R ⊗[F] B) = p + q := by
    rw [hp, hq, ← TensorProduct.tmul_add, add_sub_cancel, Algebra.TensorProduct.one_def]
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  have ht' : ((t⁻¹ : Rˣ) : R) * (t : R) = 1 := Units.inv_mul t
  rw [idempotentScalingValue_eq_smul (e := e) R t, ← hp, ← hq, FirstKindInvolution.map_add,
    FirstKindInvolution.map_smul, FirstKindInvolution.map_smul, hτp, hτq]
  simp only [add_mul, mul_add, smul_mul_smul_comm, hpp, hqq, hpq, hqp, smul_zero, zero_add,
    add_zero, ht, ht', one_smul]
  rw [add_comm]
  exact hone.symm

include he hP in
/-- The scaling unit of `e` and `1 - e` is the commutator `a P a⁻¹ P⁻¹` with
`a = t e + (1 - e)`. -/
theorem exists_idempotentScalingValue_eq_commutator (t : Rˣ) :
    ∃ a Q : (R ⊗[F] B)ˣ,
      FiniteAlgebraUnits.idempotentScalingValue (K := F) e (1 - e) R t =
        ((a * Q * a⁻¹ * Q⁻¹ : (R ⊗[F] B)ˣ) : R ⊗[F] B) := by
  set p : R ⊗[F] B := (1 : R) ⊗ₜ[F] e with hp
  set q : R ⊗[F] B := (1 : R) ⊗ₜ[F] (1 - e) with hq
  have hpp : p * p = p := by
    rw [hp, Algebra.TensorProduct.tmul_mul_tmul, mul_one, he]
  have hqq : q * q = q := by
    rw [hq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_sub_mul_one_sub_of_idempotent he]
  have hpq : p * q = 0 := by
    rw [hp, hq, Algebra.TensorProduct.tmul_mul_tmul, mul_one_sub_self_of_idempotent he,
      TensorProduct.tmul_zero]
  have hqp : q * p = 0 := by
    rw [hp, hq, Algebra.TensorProduct.tmul_mul_tmul, one_sub_mul_self_of_idempotent he,
      TensorProduct.tmul_zero]
  have hone : (1 : R ⊗[F] B) = p + q := by
    rw [hp, hq, ← TensorProduct.tmul_add, add_sub_cancel, Algebra.TensorProduct.one_def]
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  have ht' : ((t⁻¹ : Rˣ) : R) * (t : R) = 1 := Units.inv_mul t
  set s : R := ((t⁻¹ : Rˣ) : R) with hs
  have hval : ((t : R) • p + q) * (s • p + q) = 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hpp, hqq,
      hpq, hqp, smul_zero, zero_add, add_zero, smul_smul, ht', one_smul]
    exact hone.symm
  have hinv : (s • p + q) * ((t : R) • p + q) = 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hpp, hqq,
      hpq, hqp, smul_zero, zero_add, add_zero, smul_smul, ht, one_smul]
    exact hone.symm
  let a : (R ⊗[F] B)ˣ := ⟨(t : R) • p + q, s • p + q, hval, hinv⟩
  let Q : (R ⊗[F] B)ˣ := Units.map (Algebra.TensorProduct.includeRight : B →ₐ[F] R ⊗[F] B)
    P
  have hQ : (Q : R ⊗[F] B) = (1 : R) ⊗ₜ[F] (P : B) := rfl
  have hQp : (Q : R ⊗[F] B) * p = q * Q := by
    rw [hQ, hp, hq, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, hP]
  have hQq : (Q : R ⊗[F] B) * q = p * Q := by
    have h1 : (Q : R ⊗[F] B) * (p + q) = (p + q) * Q := by rw [← hone, mul_one, one_mul]
    rw [mul_add, add_mul, hQp] at h1
    rw [add_comm (p * (Q : R ⊗[F] B))] at h1
    exact add_left_cancel h1
  refine ⟨a, Q, ?_⟩
  rw [idempotentScalingValue_eq_smul (e := e) R t, ← hp, ← hq]
  change (t : R) • p + s • q = ((t : R) • p + q) * Q * (s • p + q) * ((Q⁻¹ : (R ⊗[F] B)ˣ) : R ⊗[F] B)
  have hmove : (Q : R ⊗[F] B) * (s • p + q) = (s • q + p) * Q := by
    rw [mul_add, mul_smul_comm, hQp, hQq, add_mul, smul_mul_assoc]
  rw [mul_assoc ((t : R) • p + q), hmove, ← mul_assoc, mul_assoc _ (Q : R ⊗[F] B),
    Units.mul_inv, mul_one]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hpp, hqq,
    hpq, hqp, smul_zero, zero_add, add_zero]
  abel

end Points

variable {F : Type u} (E : Type u) {B : Type u} [Field F] [Field E] [Algebra F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B] [FiniteDimensional F E]
  [FiniteDimensional F B] (τ : FirstKindInvolution F B)
  {e : B} (he : e * e = e) (hτe : τ e = 1 - e) (P : Bˣ) (hP : (P : B) * e = (1 - e) * P)

omit [FiniteDimensional F E] [FiniteDimensional F B] in
include he hτe hP in
/-- The scaling units of `e` and `1 - e` are special unitary points. -/
theorem idempotentScalingUnits_mem (R : Type u) [CommRing R] [Algebra F R] (t : Rˣ) :
    FiniteAlgebraUnits.idempotentScalingUnits (K := F) e (1 - e) he
        (one_sub_mul_one_sub_of_idempotent he) (mul_one_sub_self_of_idempotent he)
        (one_sub_mul_self_of_idempotent he) R t ∈ specialUnitaryPoints E τ R := by
  rw [mem_specialUnitaryPoints]
  refine ⟨idempotentScalingValue_mul_baseChange τ he hτe R t, ?_⟩
  obtain ⟨a, Q, hu⟩ := exists_idempotentScalingValue_eq_commutator (F := F) he P hP R t
  have hu' : FiniteAlgebraUnits.idempotentScalingUnits (K := F) e (1 - e) he
      (one_sub_mul_one_sub_of_idempotent he) (mul_one_sub_self_of_idempotent he)
      (one_sub_mul_self_of_idempotent he) R t = a * Q * a⁻¹ * Q⁻¹ := Units.ext hu
  rw [hu', map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm _ _ (relativeNorm F E B R a)⁻¹,
    mul_inv_cancel, one_mul, mul_inv_cancel]

/-- The torus `t ↦ t e + t⁻¹ (1 - e)` in the unit group scheme of `B`. -/
def idempotentUnitTorus :
    (Gm (Spec (CommRingCat.of F))).toGrp ⟶
      FiniteAlgebraUnits.groupScheme (IsometryCut.unitsBasis F B) :=
  FiniteAlgebraUnits.idempotentScalingHom e (1 - e) he
    (one_sub_mul_one_sub_of_idempotent he) (mul_one_sub_self_of_idempotent he)
    (one_sub_mul_self_of_idempotent he) (IsometryCut.unitsBasis F B)

/-- A special unitary point with coefficients in `R` lifts to an affine point of `SU(B, τ)`. -/
theorem exists_affinePoint_of_mem (R : CommAlgCat.{u} (CommRingCat.of F))
    (u : (R ⊗[F] B)ˣ) (hu : u ∈ specialUnitaryPoints E τ R) :
    ∃ z : (groupScheme E τ).affinePoints R,
      z ≫ (Corepresented.cutHom (isCutOutBy E τ)).hom.hom =
        (FiniteAlgebraUnits.affinePointsEquiv (IsometryCut.unitsBasis F B) R).symm u := by
  let hI := isCutOutBy E τ
  let z := (Corepresented.affinePointsEquiv _ (Corepresented.cutCorepresentableBy hI) R).symm
    ⟨u, hu⟩
  refine ⟨z, ?_⟩
  apply (FiniteAlgebraUnits.affinePointsEquiv (IsometryCut.unitsBasis F B) R).injective
  change Corepresented.affinePointsEquiv _ (FiniteAlgebraUnits.corepresentableBy
    (IsometryCut.unitsBasis F B)) R
    (z ≫ (Corepresented.cutHom hI).hom.hom) = _
  rw [Corepresented.cutHom, Corepresented.groupSchemeMap_affinePoints]
  rw [MulEquiv.apply_symm_apply]
  change ((Corepresented.affinePointsEquiv _ (Corepresented.cutCorepresentableBy hI) R) z).val = u
  exact congrArg Subtype.val
    ((Corepresented.affinePointsEquiv _ (Corepresented.cutCorepresentableBy hI) R).apply_symm_apply
      ⟨u, hu⟩)

variable [Infinite F]

include he hτe hP in
/-- Over an infinite field the idempotent torus factors through `SU(B, τ)`. -/
theorem exists_hyperbolicTorus :
    ∃ f : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ groupScheme E τ,
      f ≫ Corepresented.cutHom (isCutOutBy E τ) = idempotentUnitTorus (F := F) he := by
  let j := (Corepresented.cutHom (isCutOutBy E τ)).hom.hom
  have : Mono j := inferInstance
  obtain ⟨l, hl⟩ := isSplitTorus_gm.exists_factor_of_kpoints j
    (idempotentUnitTorus (F := F) he).hom.hom (by
      intro a
      let aK := GaloisPointComparison.rationalCoeffEquiv F
        (Gm (Spec (CommRingCat.of F))).toGrp a
      let u := FiniteAlgebraUnits.affinePointsEquiv (IsometryCut.unitsBasis F B)
        (CommAlgCat.of F F) (aK ≫ (idempotentUnitTorus (F := F) he).hom.hom)
      have hu : u ∈ specialUnitaryPoints E τ (CommAlgCat.of F F) := by
        change FiniteAlgebraUnits.affinePointsEquiv (IsometryCut.unitsBasis F B)
          (CommAlgCat.of F F) (aK ≫ (idempotentUnitTorus (F := F) he).hom.hom) ∈ _
        rw [idempotentUnitTorus, FiniteAlgebraUnits.idempotentScalingHom_affinePoints]
        exact idempotentScalingUnits_mem E τ he hτe P hP _ _
      obtain ⟨z, hz⟩ := exists_affinePoint_of_mem E τ (CommAlgCat.of F F) u hu
      have hz' : z ≫ j = aK ≫ (idempotentUnitTorus (F := F) he).hom.hom :=
        hz.trans ((FiniteAlgebraUnits.affinePointsEquiv
          (IsometryCut.unitsBasis F B) (CommAlgCat.of F F)).symm_apply_apply _)
      let z₀ := (GaloisPointComparison.rationalCoeffEquiv F (groupScheme E τ)).symm z
      refine ⟨z₀, ?_⟩
      change rationalPoints.map (Corepresented.cutHom (isCutOutBy E τ)) z₀ =
        rationalPoints.map (idempotentUnitTorus (F := F) he) a
      apply (GaloisPointComparison.rationalCoeffEquiv F
        (FiniteAlgebraUnits.groupScheme (IsometryCut.unitsBasis F B))).injective
      rw [GaloisPointComparison.rationalCoeffEquiv_map,
        GaloisPointComparison.rationalCoeffEquiv_map]
      simpa only [affinePointsTarget_apply, z₀, MulEquiv.apply_symm_apply] using hz')
  have : IsMonHom l :=
    { one_hom := by
        apply (cancel_mono j).mp
        rw [Category.assoc, hl, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        apply (cancel_mono j).mp
        rw [Category.assoc, hl, IsMonHom.mul_hom, Category.assoc,
          IsMonHom.mul_hom, CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, hl] }
  exact ⟨Grp.homMk l, Grp.hom_ext _ _ hl⟩

include he hτe in
/-- The idempotent torus is nontrivial: `e ≠ 0` because `τ e = 1 - e`. -/
theorem idempotentUnitTorus_ne_zero : idempotentUnitTorus (F := F) he ≠ 0 := by
  classical
  intro hz
  obtain ⟨c, hc⟩ := ({0, 1} : Finset F).exists_notMem
  have hc' : c ≠ 0 ∧ c ≠ 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hc
  let t := Units.mk0 c hc'.1
  let a := (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F F)).symm t
  have ha0 : a ≫ (idempotentUnitTorus (F := F) he).hom.hom = 1 := by
    rw [hz]
    exact MonObj.comp_one a
  have hm := FiniteAlgebraUnits.idempotentScalingHom_affinePoints e (1 - e) he
    (one_sub_mul_one_sub_of_idempotent he) (mul_one_sub_self_of_idempotent he)
    (one_sub_mul_self_of_idempotent he) (IsometryCut.unitsBasis F B) (CommAlgCat.of F F) a
  change FiniteAlgebraUnits.affinePointsEquiv (IsometryCut.unitsBasis F B) (CommAlgCat.of F F)
    (a ≫ (idempotentUnitTorus (F := F) he).hom.hom) = _ at hm
  rw [ha0, _root_.map_one, MulEquiv.apply_symm_apply] at hm
  have hv := congrArg (fun x : (F ⊗[F] B)ˣ => Algebra.TensorProduct.lid F B (x : F ⊗[F] B)) hm
  simp only [Units.val_one, _root_.map_one] at hv
  change (1 : B) = Algebra.TensorProduct.lid F B
    (FiniteAlgebraUnits.idempotentScalingValue (K := F) e (1 - e) F t) at hv
  rw [idempotentScalingValue_eq_smul (e := e) F t, _root_.map_add, map_smul, map_smul,
    Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lid_tmul, one_smul, one_smul] at hv
  have he0 : e = 0 := by
    have h1 : e * 1 = e * ((t : F) • e + ((t⁻¹ : Fˣ) : F) • (1 - e)) := by rw [← hv]
    rw [mul_one, mul_add, mul_smul_comm, mul_smul_comm, he, mul_one_sub_self_of_idempotent he,
      smul_zero, add_zero] at h1
    have h2 : ((t : F) - 1) • e = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    have ht1 : (t : F) - 1 ≠ 0 := sub_ne_zero.mpr hc'.2
    exact (smul_eq_zero.mp h2).resolve_left ht1
  have h01 : (0 : B) = 1 := by
    have := hτe
    rw [he0, FirstKindInvolution.map_zero, sub_zero] at this
    exact this
  exact zero_ne_one h01

include he hτe hP in
/-- **Hyperbolic idempotents make `SU(B, τ)` isotropic.** If `B` has an idempotent `e` with
`τ e = 1 - e` and a unit `P` with `P e = (1 - e) P`, then `SU(B, τ)` over an infinite field
receives a nontrivial homomorphism from the multiplicative group. -/
theorem exists_ne_zero_hom_gm :
    ∃ f : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ groupScheme E τ, f ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_hyperbolicTorus E τ he hτe P hP
  refine ⟨f, fun h0 => idempotentUnitTorus_ne_zero τ he hτe ?_⟩
  rw [← hf, h0, Limits.zero_comp]

include he hτe hP in
/-- Under the same hypotheses `SU(B, τ)` is not anisotropic. -/
theorem not_isAnisotropic_of_idempotent : ¬ IsAnisotropic (groupScheme E τ) := by
  intro hA
  obtain ⟨f, hf⟩ := exists_ne_zero_hom_gm E τ he hτe P hP
  exact hf (hA.hom_eq_zero_of_isSplitTorus isSplitTorus_gm f)

end Langlands.GroupScheme.UnitaryAlgebra
