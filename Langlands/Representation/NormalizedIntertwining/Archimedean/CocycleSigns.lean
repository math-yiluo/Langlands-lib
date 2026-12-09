import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleEpsilon
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleHaar
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactPicture
import Langlands.Group.GL.BlockIwahoriDefinitions
import Langlands.Global.RankinSelberg.ComplexPlaceMinusOneScalar
import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleReduction
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction

/-! # Central signs of archimedean Langlands quotients -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open scoped NNReal

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem toUnits_neg_one {F : Type} [RCLike F] (n : ℕ) :
    Unitary.toUnits (-1 : Matrix.unitaryGroup (Fin n) F) = (-1 : GeneralLinear n F) := by
  apply Units.ext
  change ((-1 : Matrix.unitaryGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) = _
  rw [Unitary.coe_neg, Units.val_neg, Units.val_one, OneMemClass.coe_one]

/-- The central element `-1` acts on the real Langlands quotient by the determinant of
its parameter at `-1`. -/
theorem IsRealLanglandsParameter.mul_neg_one {n : ℕ} {b : Block ℝ n} {ds : List RealBlock}
    (hd : IsRealLanglandsParameter b ds) (hb : IsIrreducibleGKModule b.gkRep b.gkLie)
    (f : b.KFinite) (g : GeneralLinear n ℝ) :
    f.val (g * -1) = (RealJacquet.determinant ds (-1) : ℂ) * f.val g := by
  obtain ⟨hr, _, _, q, hq0, hq⟩ := hd
  obtain ⟨v, rfl⟩ := hq.surjective hb hq0 f
  have hv : realStandardRep n ds (-1) v = (RealJacquet.determinant ds (-1) : ℂ) • v := by
    apply Subtype.ext
    funext x
    rw [realStandardRep_apply_coe]
    change v.val (x * Unitary.toUnits (-1 : Matrix.unitaryGroup (Fin n) ℝ)) = _
    rw [toUnits_neg_one]
    exact RealJacquet.standard_mul_minusOne ds hr v x
  have h := hq.map_realStandardRep (-1) v
  rw [hv, map_smul] at h
  have hg := congrArg (fun w : b.KFinite => w.val g) h.symm
  change (q v).val (g * Unitary.toUnits (-1 : Matrix.unitaryGroup (Fin n) ℝ)) = _ at hg
  rwa [toUnits_neg_one] at hg

/-- The central element `-1` acts on the complex Langlands quotient by the product of
its parameter characters at `-1`. -/
theorem IsComplexLanglandsParameter.mul_neg_one {n : ℕ} {b : Block ℂ n}
    {ds : List ComplexCharacterData} (hd : IsComplexLanglandsParameter b ds)
    (hb : IsIrreducibleGKModule b.gkRep b.gkLie) (f : b.KFinite) (g : GeneralLinear n ℂ) :
    f.val (g * -1) = complexCentralSign ds * f.val g := by
  obtain ⟨hn, _, q, hq0, hq⟩ := hd
  have hqK (k) (v) : q (complexStandardRep n ds k v) = b.gkRep k (q v) :=
    hq.map_complexStandardRep k v
  have hqL (X) (v) : q (complexStandardLie n ds X v) = b.gkLie X (q v) :=
    hq.map_complexStandardLie X v
  have hrange : IsGKSubmodule b.gkRep b.gkLie q.range := by
    constructor
    · rintro k _ ⟨v, rfl⟩
      exact ⟨_, hqK k v⟩
    · rintro X _ ⟨v, rfl⟩
      exact ⟨_, hqL X v⟩
  have hsurj : Function.Surjective q := by
    rcases hb.2 _ hrange.1 hrange.2 with h | h
    · exact (hq0 (LinearMap.range_eq_bot.mp h)).elim
    · exact LinearMap.range_eq_top.mp h
  obtain ⟨v, rfl⟩ := hsurj f
  have hv : complexStandardRep n ds (-1) v = complexCentralSign ds • v := by
    apply Subtype.ext
    rw [complexStandardRep, principalSeriesRep_apply_coe, toUnits_neg_one]
    exact ComplexPlaceMinusOne.rightTranslation_neg_one n ds hn v.val v.2.1
  have h := hqK (-1) v
  rw [hv, map_smul] at h
  have hg := congrArg (fun w : b.KFinite => w.val g) h.symm
  change (q v).val (g * Unitary.toUnits (-1 : Matrix.unitaryGroup (Fin n) ℂ)) = _ at hg
  rwa [toUnits_neg_one] at hg

private theorem scalar_neg_one {F : Type} [RCLike F] {n : ℕ} :
    (GeneralLinear.scalar (-1 : Fˣ) : GeneralLinear n F) = -1 := by
  apply Units.ext
  change Matrix.diagonal (fun _ : Fin n => ((-1 : Fˣ) : F)) =
    ((-1 : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)
  rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one,
    ← Matrix.diagonal_neg, Matrix.diagonal_one]

private theorem normalizedDeterminantAbs_neg_one {F : Type} [RCLike F] (n : ℕ) :
    normalizedDeterminantAbs F n (-1) = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [normalizedDeterminantAbs_apply, Units.val_neg, Units.val_one, Matrix.det_neg]
  simp

private theorem mul_neg_one_pow {F : Type} [RCLike F] {n : ℕ}
    (φ : GeneralLinear n F → ℂ) (c : ℂ)
    (hφ : ∀ g, φ (g * -1) = c * φ g) (g : GeneralLinear n F) (d : ℕ) :
    φ (g * (-1) ^ d) = c ^ d * φ g := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, hφ, ih, pow_succ]
    ring

section BlockSigns

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {s : Fin B.length → ℂ}

private theorem compactRestriction_mul_signs (f : inducedKFinite π s) (k : unitaryCompact F N)
    (c : Fin B.length → ℂ) (d : Fin B.length → ℕ)
    (hc : ∀ i (v : (π i).KFinite) g, v.val (g * -1) = c i * v.val g) (m : B.Levi F) :
    compactRestriction f k (m * fun i => (-1) ^ d i) =
      (∏ i, c i ^ d i) * compactRestriction f k m := by
  let m' (J : Finset (Fin B.length)) : B.Levi F :=
    fun i => if i ∈ J then m i * (-1) ^ d i else m i
  have h (J : Finset (Fin B.length)) :
      compactRestriction f k (m' J) =
        (∏ i ∈ J, c i ^ d i) * compactRestriction f k m := by
    induction J using Finset.induction_on with
    | empty => simp [m']
    | @insert i J hi ih =>
      let v : (π i).KFinite :=
        ⟨fun x => compactRestriction f k (Function.update (m' J) i x),
          compactRestriction_partialEval_mem_KFinite B f k i (m' J)⟩
      have hu : Function.update (m' J) i (m i * (-1) ^ d i) = m' (insert i J) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [m']
        · simp [m', hj]
      have ht : Function.update (m' J) i (m i) = m' J := by
        have hm : m' J i = m i := ite_eq_right hi
        rw [← hm, Function.update_eq_self]
      have hv := mul_neg_one_pow v.val (c i) (hc i v) (m i) (d i)
      change compactRestriction f k (Function.update (m' J) i (m i * (-1) ^ d i)) =
        c i ^ d i * compactRestriction f k (Function.update (m' J) i (m i)) at hv
      rw [hu, ht, ih, ← mul_assoc] at hv
      rwa [Finset.prod_insert hi]
  change compactRestriction f k (fun i => m i * (-1) ^ d i) = _
  simpa only [m', Finset.mem_univ, ite_true] using h Finset.univ

private theorem left_mul_blockSigns (f : inducedKFinite π s)
    (c : Fin B.length → ℂ) (d : Fin B.length → ℕ)
    (hc : ∀ i (v : (π i).KFinite) g, v.val (g * -1) = c i * v.val g) (g : GeneralLinear N F) :
    f.val (B.blockScalar F (fun i => (-1 : Fˣ) ^ d i) * g) =
      (∏ i, c i ^ d i) * f.val g := by
  let a : Fin B.length → Fˣ := fun i => (-1) ^ d i
  have ha (i : Fin B.length) : B.blockScalarLevi F a i = (-1) ^ d i := by
    rw [B.blockScalarLevi_apply, show a i = (-1 : Fˣ) ^ d i from rfl, map_pow, scalar_neg_one]
  obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_unitary B g
  have hf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f.val (u * g) = f.val g :=
    (f.property.1.2 []).1
  have hcov : B.blockScalar F a * (u.val * B.leviEmbedding F m * k.val) =
      (B.blockScalar F a * u.val * (B.blockScalar F a)⁻¹) *
        (B.leviEmbedding F (m * B.blockScalarLevi F a) * k.val) := by
    have hprod : B.leviEmbedding F (m * B.blockScalarLevi F a) =
        B.blockScalar F a * B.leviEmbedding F m := by
      rw [← B.blockScalarLevi_commute F a m, map_mul]
      rfl
    rw [hprod]
    group
  change f.val (B.blockScalar F a * (u.val * B.leviEmbedding F m * k.val)) = _
  rw [hcov, hf _ (B.blockScalar_conj_mem_unipotentSubgroup F a u.2),
    mul_assoc u.val, hf _ u.2]
  have hchar :
      inducingCharacter B s (m * B.blockScalarLevi F a) = inducingCharacter B s m := by
    unfold inducingCharacter
    simp only [Pi.mul_apply, ha, map_mul, map_pow, normalizedDeterminantAbs_neg_one,
      one_pow, mul_one]
  have hslice := compactRestriction_mul_signs f k c d hc m
  change compactRestriction f k (m * fun i => (-1) ^ d i) = _ at hslice
  have hsign : B.blockScalarLevi F a = fun i => (-1) ^ d i := funext ha
  rw [← hsign] at hslice
  change (inducingCharacter B s (m * B.blockScalarLevi F a))⁻¹ *
      f.val (B.leviEmbedding F (m * B.blockScalarLevi F a) * k.val) =
    _ * ((inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val)) at hslice
  rw [hchar, mul_left_comm (∏ i, c i ^ d i)] at hslice
  exact mul_left_cancel₀ (inv_ne_zero (inducingCharacter_ne_zero (B := B) s m)) hslice

private def adjacentSignExponent (k k' : Fin B.length) (i : Fin B.length) : ℕ :=
  if i = k then B.size k' else if i = k' then B.size k else 0

private theorem weylRepresentative_simpleReflection_mul_eq_blockScalar {k k' : Fin B.length}
    (hk : k.val + 1 = k'.val) :
    weylRepresentative F (permutedShape B (simpleReflection k k')) (simpleReflection k k') *
      weylRepresentative F B (simpleReflection k k') =
      B.blockScalar F (fun i => (-1 : Fˣ) ^ adjacentSignExponent k k' i) := by
  apply Units.ext
  rw [weylRepresentative_simpleReflection_mul F (B := B) hk, B.coe_blockScalar]
  congr 1

/-- The product of the opposite adjacent signed lifts is an involution. -/
theorem weylRepresentative_simpleReflection_pair_sq {k k' : Fin B.length}
    (hk : k.val + 1 = k'.val) :
    (weylRepresentative F (permutedShape B (simpleReflection k k')) (simpleReflection k k') *
      weylRepresentative F B (simpleReflection k k')) ^ 2 = 1 := by
  rw [weylRepresentative_simpleReflection_mul_eq_blockScalar hk, ← map_pow]
  have h : (fun i => (-1 : Fˣ) ^ adjacentSignExponent k k' i) ^ 2 = 1 := by
    funext i
    apply Units.ext
    change ((((-1 : Fˣ) ^ adjacentSignExponent k k' i) ^ 2 : Fˣ) : F) = 1
    rw [← pow_mul, Nat.mul_comm (adjacentSignExponent k k' i) 2, pow_mul]
    simp
  rw [h, map_one]

/-- The product of the signed lifts of an adjacent block swap acts on an induced vector
by the product of the two central signs, each raised to the other block's size. -/
theorem left_mul_weylRepresentative_simpleReflection_pair
    {k k' : Fin B.length} (hk : k.val + 1 = k'.val)
    (f : inducedKFinite π s) (c : Fin B.length → ℂ)
    (hc : ∀ i (v : (π i).KFinite) g, v.val (g * -1) = c i * v.val g) (g : GeneralLinear N F) :
    f.val ((weylRepresentative F (permutedShape B (simpleReflection k k'))
      (simpleReflection k k') * weylRepresentative F B (simpleReflection k k')) * g) =
      (c k ^ B.size k' * c k' ^ B.size k) * f.val g := by
  rw [weylRepresentative_simpleReflection_mul_eq_blockScalar hk,
    left_mul_blockSigns f c (adjacentSignExponent k k') hc]
  have hne : k ≠ k' := by
    intro h
    subst k'
    omega
  have hprod : (∏ i, c i ^ adjacentSignExponent k k' i) =
      ∏ i ∈ ({k, k'} : Finset (Fin B.length)), c i ^ adjacentSignExponent k k' i := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [adjacentSignExponent, hi.1, hi.2]
  rw [hprod, Finset.prod_insert (by simpa using hne), Finset.prod_singleton]
  simp [adjacentSignExponent, Ne.symm hne]

end BlockSigns

/-- Over `ℝ`, the scalar of the two opposite signed lifts is the product of the
two epsilon factors times the two product-measure scales. -/
theorem real_left_mul_weylRepresentative_simpleReflection_pair
    {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B} {s : Fin B.length → ℂ}
    {k k' : Fin B.length} (hk : k.val + 1 = k'.val) {ds : Fin B.length → List RealBlock}
    (hd : IsBlockParameters realParameterSystem π ds) (hb : ∀ i, (π i).IsIrreducibleAdmissible)
    (f : inducedKFinite π s) (a : ℝˣ) (z : ℂ) (g : GeneralLinear N ℝ) :
    f.val ((weylRepresentative ℝ (permutedShape B (simpleReflection k k'))
      (simpleReflection k k') * weylRepresentative ℝ B (simpleReflection k k')) * g) =
      (((realParameterSystem.pairEpsilon (ds k) ((ds k').map realParameterSystem.dual) a z : ℂ) *
        (realParameterSystem.pairEpsilon (ds k') ((ds k).map realParameterSystem.dual) a (-z) : ℂ)) *
        ((NNReal.sqrt ‖(a : ℝ)‖₊ : ℂ) ^ 2) ^ (B.size k * B.size k')) * f.val g := by
  have hp (i) : IsRealLanglandsParameter (π i) (ds i) := hd i
  rw [left_mul_weylRepresentative_simpleReflection_pair hk f
    (fun i => (RealJacquet.determinant (ds i) (-1) : ℂ))
    (fun i => (hp i).mul_neg_one (hb i).1), real_pairEpsilon_mul_opposite, (hp k).1, (hp k').1]
  have hscale : ((NNReal.sqrt ‖(a : ℝ)‖₊ : ℂ) ^ 2) ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)).ne'
  congr 1
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hscale, one_pow, mul_one]

/-- Over `ℂ`, the scalar of the two opposite signed lifts is the product of the
two epsilon factors times the two product-measure scales. -/
theorem complex_left_mul_weylRepresentative_simpleReflection_pair
    {N : ℕ} {B : BlockShape N} {π : Blocks ℂ B} {s : Fin B.length → ℂ}
    {k k' : Fin B.length} (hk : k.val + 1 = k'.val)
    {ds : Fin B.length → List ComplexCharacterData}
    (hd : IsBlockParameters complexParameterSystem π ds)
    (hb : ∀ i, (π i).IsIrreducibleAdmissible)
    (f : inducedKFinite π s) (a : ℂˣ) (z : ℂ) (g : GeneralLinear N ℂ) :
    f.val ((weylRepresentative ℂ (permutedShape B (simpleReflection k k'))
      (simpleReflection k k') * weylRepresentative ℂ B (simpleReflection k k')) * g) =
      (((complexParameterSystem.pairEpsilon (ds k) ((ds k').map complexParameterSystem.dual) a z : ℂ) *
        (complexParameterSystem.pairEpsilon (ds k') ((ds k).map complexParameterSystem.dual) a (-z) : ℂ)) *
        ((‖(a : ℂ)‖ : ℂ) ^ 2) ^ (B.size k * B.size k')) * f.val g := by
  have hp (i) : IsComplexLanglandsParameter (π i) (ds i) := hd i
  rw [left_mul_weylRepresentative_simpleReflection_pair hk f
    (fun i => complexCentralSign (ds i)) (fun i => (hp i).mul_neg_one (hb i).1),
    complex_pairEpsilon_mul_opposite, (hp k).1, (hp k').1]
  have hscale : ((‖(a : ℂ)‖ : ℂ) ^ 2) ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero
  congr 1
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hscale, one_pow, mul_one]

end Langlands.NormalizedIntertwining.Archimedean
