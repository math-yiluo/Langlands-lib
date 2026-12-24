import Langlands.Endoscopy.Weighted.AssociatedExponential
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Langlands.GroupScheme.Torus.GmEndomorphismsProof
import Langlands.GroupScheme.MultiplicativePointTopology
import Langlands.GroupScheme.SmoothProducts
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Tactic.Module

/-! # A cocharacter from two polynomial exponentials -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe u v

namespace Langlands.Endoscopy.Weighted.GradedNilpotent.AssociatedConstruction

section Word

variable {K : Type u} [Field K]

theorem common_powers (k : Type u) [Field k] [Finite k] [Algebra k K]
    [Algebra.IsAlgebraic k K] (s t : Kˣ) :
    ∃ (z : Kˣ) (m n : ℕ), z ^ m = s ∧ z ^ n = t := by
  let S : Set K := {(s : K), (t : K)}
  let E := IntermediateField.adjoin k S
  have : Finite S := by unfold S; infer_instance
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite k
  obtain ⟨z, hz⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
  have h (x : Kˣ) (hx : (x : K) ∈ S) :
      ∃ n : ℕ, (Units.map E.val.toMonoidHom z) ^ n = x := by
    let y : E := ⟨x, IntermediateField.subset_adjoin k S hx⟩
    have hy : y ≠ 0 := fun he => x.ne_zero (congrArg (fun a : E => (a : K)) he)
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hz (Units.mk0 y hy))
    exact ⟨n, by rw [← map_pow, hn]; exact Units.ext rfl⟩
  obtain ⟨m, hm⟩ := h s (by simp [S])
  obtain ⟨n, hn⟩ := h t (by simp [S])
  exact ⟨_, m, n, hm, hn⟩

theorem sandwich_mul {A : Type v} [Group A] (d : Kˣ → A) (hd : d 1 = 1)
    (h : ∀ s t, d (s ^ 2 * t) = d s * d t * d s)
    (k : Type u) [Field k] [Finite k] [Algebra k K] [Algebra.IsAlgebraic k K]
    (s t : Kˣ) : d (s * t) = d s * d t := by
  have hp (z : Kˣ) (n : ℕ) : d (z ^ n) = d z ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [hd]
    | one => simp
    | more n ih _ =>
      rw [show z ^ (n+2) = z ^ 2 * z ^ n by rw [add_comm, pow_add], h, ih,
        ← pow_succ', ← pow_succ]
  obtain ⟨z, m, n, rfl, rfl⟩ := common_powers k s t
  rw [← pow_add, hp, hp, hp, pow_add]

variable {H : GroupScheme (Spec (CommRingCat.of K))} {f g : K → Lie.AffinePoints H K}

def diagonalWord (f g : K → Lie.AffinePoints H K) (t : Kˣ) :=
  weylWord f g t * (weylWord f g 1)⁻¹

structure WordSwap (f g : K → Lie.AffinePoints H K) : Prop where
  upper : ∀ (t : Kˣ) (a : K),
    MulAut.conj (weylWord f g t) (f a) = g (-((t : K)⁻¹ ^ 2 * a))
  lower : ∀ (t : Kˣ) (a : K),
    MulAut.conj (weylWord f g t) (g a) = f (-((t : K) ^ 2 * a))

namespace WordSwap

variable (h : WordSwap f g)
include h

theorem scale_upper (t : Kˣ) (a : K) :
    MulAut.conj (diagonalWord f g t) (f a) = f ((t : K) ^ 2 * a) := by
  have ha : (MulAut.conj (weylWord f g 1))⁻¹ (f a) = g (-a) := by
    apply (MulAut.conj (weylWord f g 1)).injective
    rw [h.lower]
    simp
    group
  rw [diagonalWord, map_mul, map_inv, MulAut.mul_apply, ha, h.lower, mul_neg, neg_neg]

theorem scale_lower (t : Kˣ) (a : K) :
    MulAut.conj (diagonalWord f g t) (g a) = g ((t : K)⁻¹ ^ 2 * a) := by
  have ha : (MulAut.conj (weylWord f g 1))⁻¹ (g a) = f (-a) := by
    apply (MulAut.conj (weylWord f g 1)).injective
    rw [h.upper]
    simp
    group
  rw [diagonalWord, map_mul, map_inv, MulAut.mul_apply, ha, h.upper, mul_neg, neg_neg]

theorem scale_word (s t : Kˣ) :
    MulAut.conj (diagonalWord f g s) (weylWord f g t) = weylWord f g (s ^ 2 * t) := by
  unfold weylWord
  rw [map_mul, map_mul, h.scale_upper, h.scale_lower, Units.val_mul, Units.val_pow_eq_pow_val,
    mul_inv, inv_pow, mul_neg]

theorem square_fixed (s : Kˣ) :
    MulAut.conj (weylWord f g 1 ^ 2) (diagonalWord f g s) = diagonalWord f g s := by
  have hw (t : Kˣ) :
      MulAut.conj (weylWord f g 1 ^ 2) (weylWord f g t) = weylWord f g t := by
    rw [map_pow, sq, MulAut.mul_apply]
    rw [show weylWord f g t = f t * g (-(t : K)⁻¹) * f t from rfl]
    simp only [map_mul, h.upper, h.lower, Units.val_one, inv_one, one_pow, one_mul, neg_neg]
  rw [diagonalWord, map_mul, map_inv, hw, hw]

theorem square_eq [IsAlgClosed K] (t : Kˣ) :
    weylWord f g t ^ 2 = weylWord f g 1 ^ 2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t : K) zero_lt_two
  have hr0 : r ≠ 0 := fun he => t.ne_zero (by rw [← hr, he, zero_pow (by decide : 2 ≠ 0)])
  let s := Units.mk0 r hr0
  have hs : s ^ 2 * 1 = t := by rw [mul_one]; exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hr)
  have hc := h.square_fixed s
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hc
  rw [← hs, ← h.scale_word, ← map_pow, MulAut.conj_apply, ← hc, mul_inv_cancel_right]

theorem invert [IsAlgClosed K] (t : Kˣ) :
    weylWord f g 1 * diagonalWord f g t * (weylWord f g 1)⁻¹ = (diagonalWord f g t)⁻¹ := by
  have he := h.square_eq t
  rw [sq, sq] at he
  unfold diagonalWord
  calc
    _ = weylWord f g 1 * ((weylWord f g t)⁻¹ * (weylWord f g t * weylWord f g t)) *
        (weylWord f g 1)⁻¹ * (weylWord f g 1)⁻¹ := by group
    _ = _ := by rw [he]; group

theorem sandwich [IsAlgClosed K] (s t : Kˣ) :
    diagonalWord f g (s ^ 2 * t) =
      diagonalWord f g s * diagonalWord f g t * diagonalWord f g s := by
  have hi := h.invert s
  rw [mul_inv_eq_iff_eq_mul] at hi
  have hi' : (diagonalWord f g s)⁻¹ * (weylWord f g 1)⁻¹ =
      (weylWord f g 1)⁻¹ * diagonalWord f g s := by
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv hi
  change weylWord f g (s ^ 2 * t) * _ = _ * (weylWord f g t * _) * _
  rw [← h.scale_word, MulAut.conj_apply, mul_assoc _ (diagonalWord f g s)⁻¹, hi']
  simp only [mul_assoc]

theorem mul [IsAlgClosed K] (k : Type u) [Field k] [Finite k] [Algebra k K]
    [Algebra.IsAlgebraic k K] (s t : Kˣ) :
    diagonalWord f g (s * t) = diagonalWord f g s * diagonalWord f g t :=
  sandwich_mul _ (mul_inv_cancel _) h.sandwich k s t

end WordSwap

end Word

section RegularWord

open Opposite CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  {f g : K → Lie.AffinePoints H K}

def evalLaurent (s : Kˣ) : LaurentPolynomial K →ₐ[K] K where
  toRingHom := LaurentPolynomial.eval₂ (RingHom.id K) s
  commutes' := fun r => LaurentPolynomial.eval₂_C _ _ r

theorem evalLaurent_coord (s : Kˣ) :
    Units.map (evalLaurent s).toMonoidHom (Gm.relativeCoordUnit K) = s := by
  apply Units.ext
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
  simp

theorem specialization_unit (s : Kˣ) :
    (Gm.affinePointsEquiv (Spec.algebraMap K K)).symm s ≫
        (Gm.relativeLaurentIso (CommRingCat.of K)).hom =
      (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (evalLaurent s)).op := by
  let R := CommRingCat.of K
  let e := Gm.relativeLaurentIso R
  apply (cancel_mono e.inv).mp
  rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  apply (Gm.affineUnitsEquiv R (CommAlgCat.of R K)).injective
  change (Gm.affineUnitsEquiv R _ ((Gm.affineUnitsEquiv R _).symm s)) =
    Gm.affineUnitsEquiv R _ (affinePointMap (Gm (Spec R)).toGrp
      (CommAlgCat.ofHom (evalLaurent s)) (Gm.universalPoint R))
  rw [MulEquiv.apply_symm_apply, Gm.affineUnitsEquiv_naturality]
  have he : Gm.affineUnitsEquiv R (CommAlgCat.of R (LaurentPolynomial K))
      (Gm.universalPoint R) = Gm.relativeCoordUnit K :=
    Units.ext (Gm.affinePointsEquiv_universalPoint R)
  rw [he]
  exact (evalLaurent_coord s).symm

theorem evalLaurent_curve {q : Lie.AffinePoints H (Polynomial K)}
    (hq : ∀ a : K, Lie.affineMap H (Polynomial.aeval a) q = f a)
    (x : LaurentPolynomial K) (s : Kˣ) :
    Lie.affineMap H (evalLaurent s) (Lie.affineMap H (Polynomial.aeval x) q) =
      f (evalLaurent s x) := by
  have he : (evalLaurent s).comp (Polynomial.aeval x) =
      Polynomial.aeval (evalLaurent s x) := by ext; simp
  rw [← Lie.affineMap_comp, he, hq]

theorem regular_diagonal (hf : IsPolynomialCurve f) (hg : IsPolynomialCurve g) :
    ∃ p : (Gm (Spec (CommRingCat.of K))).X ⟶ H.X, ∀ t : Kˣ,
      (Gm.affinePointsEquiv (Spec.algebraMap K K)).symm t ≫ p = diagonalWord f g t := by
  obtain ⟨q, hq⟩ := hf
  obtain ⟨r, hr⟩ := hg
  let w (s : (LaurentPolynomial K)ˣ) : Lie.AffinePoints H (LaurentPolynomial K) :=
    Lie.affineMap H (Polynomial.aeval (s : LaurentPolynomial K)) q *
    Lie.affineMap H (Polynomial.aeval (-(↑(s⁻¹) : LaurentPolynomial K))) r *
    Lie.affineMap H (Polynomial.aeval (s : LaurentPolynomial K)) q
  have hw (s : (LaurentPolynomial K)ˣ) (t : Kˣ) :
      Lie.affineMap H (evalLaurent t) (w s) =
        weylWord f g (Units.map (evalLaurent t).toMonoidHom s) := by
    unfold w weylWord
    rw [map_mul, map_mul, evalLaurent_curve hq, evalLaurent_curve hr, map_neg,
      ← Units.val_inv_eq_inv_val, ← map_inv]
    rfl
  refine ⟨(Gm.relativeLaurentIso (CommRingCat.of K)).hom ≫
    (w (Gm.relativeCoordUnit K) * (w 1)⁻¹), fun t => ?_⟩
  rw [← Category.assoc, specialization_unit]
  change Lie.affineMap H (evalLaurent t) (w (Gm.relativeCoordUnit K) * (w 1)⁻¹) = _
  rw [map_mul, map_inv, hw, hw, evalLaurent_coord, map_one]
  rfl

theorem isMonHom_of_field_mul [IsAlgClosed K] [IsAffineHom H.X.hom]
    (p : (Gm (Spec (CommRingCat.of K))).X ⟶ H.X)
    (hm : ∀ x y : Lie.AffinePoints (Gm (Spec (CommRingCat.of K))).toGrp K,
      (x * y) ≫ p = (x ≫ p) * (y ≫ p)) : IsMonHom p := by
  let S := Spec (CommRingCat.of K)
  let X := (Gm S).X
  have hself : Spec.algebraMap K K = 𝟙 S := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hm' : ∀ x y : Over.mk (𝟙 S) ⟶ X, (x * y) ≫ p = (x ≫ p) * (y ≫ p) := by
    rw [← hself]
    exact hm
  constructor
  · have he := hm' 1 1
    rw [one_mul] at he
    have he' := mul_left_cancel ((mul_one _).trans he)
    have hu : toUnit (Over.mk (𝟙 S)) = 𝟙 (𝟙_ (Over S)) := toUnit_unique _ _
    simp only [Hom.one_def, hu] at he'
    erw [Category.id_comp, Category.id_comp] at he'
    exact he'.symm
  · have : Smooth (X ⊗ X).hom := smooth_tensor X X (smooth_gm _) (smooth_gm _)
    have : IsReduced (X ⊗ X).left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
        K _ (X ⊗ X).hom
    apply hom_ext_rationalPoints
    intro z
    let x := z ≫ fst X X
    let y := z ≫ snd X X
    have hz : lift x y = z := by simp [x, y]
    have hxy : lift x y ≫ (p ⊗ₘ p) = lift (x ≫ p) (y ≫ p) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← hz, ← Category.assoc, ← Category.assoc, hxy]
    exact hm' x y

theorem WordSwap.exists_cocharacter [IsAlgClosed K] [IsAffineHom H.X.hom]
    (h : WordSwap f g) (hf : IsAdditiveCurve f) (hg : IsAdditiveCurve g)
    (k : Type u) [Field k] [Finite k] [Algebra k K] [Algebra.IsAlgebraic k K] :
    ∃ φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H, IsWeylWordCocharacter f g φ := by
  obtain ⟨p, hp⟩ := regular_diagonal hf.1 hg.1
  have : IsMonHom p := by
    apply isMonHom_of_field_mul
    intro x y
    let e := Gm.affinePointsEquiv (Spec.algebraMap K K)
    obtain ⟨s, rfl⟩ := e.symm.surjective x
    obtain ⟨t, rfl⟩ := e.symm.surjective y
    erw [← e.symm.map_mul s t, hp, hp, hp, h.mul k]
  let φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H := Grp.homMk p
  refine ⟨φ, hf, hg, fun t => ?_⟩
  have ht : cocharacterValue φ t = diagonalWord f g t := hp t
  rw [ht]
  exact ⟨rfl, h.scale_upper t, h.invert t⟩

end RegularWord

section TripleAction

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  {f g : K → Lie.AffinePoints H K}

theorem IsAdditiveCurve.zero (hf : IsAdditiveCurve f) : f 0 = 1 :=
  mul_left_cancel (show f 0 * f 0 = f 0 * 1 by rw [← hf.2, add_zero, mul_one])

theorem IsAdditiveCurve.neg (hf : IsAdditiveCurve f) (a : K) : f (-a) = (f a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hf.2, neg_add_cancel, IsAdditiveCurve.zero hf])

theorem weylWord_neg (hf : IsAdditiveCurve f) (hg : IsAdditiveCurve g) (t : Kˣ) :
    weylWord f g (-t) = (weylWord f g t)⁻¹ := by
  simp only [weylWord, Units.val_neg, inv_neg, IsAdditiveCurve.neg hf, IsAdditiveCurve.neg hg, mul_inv_rev, mul_assoc]

variable [IsAffineHom H.X.hom] {X Y D : Additive (lieKernel H K)}

theorem IsAdjointExponential.apply (hf : IsAdjointExponential X f)
    (a : K) (z : Additive (lieKernel H K)) :
    adjoint H K (f a) z = ∑ i ∈ Finset.range (ringChar K),
      (a ^ i / (i.factorial : K)) • ((LieAlgebra.ad K _ X ^ i) z) := by
  rw [hf.2, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

theorem IsAdjointExponential.fixed (hf : IsAdjointExponential X f)
    (hp : 0 < ringChar K) (a : K) (z : Additive (lieKernel H K)) (hz : ⁅X,z⁆ = 0) :
    adjoint H K (f a) z = z := by
  rw [IsAdjointExponential.apply hf, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)]
  · simp
  intro i _ hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [pow_succ (LieAlgebra.ad K _ X), Module.End.mul_apply, LieAlgebra.ad_apply, hz,
    map_zero, smul_zero]

theorem two_ne_zero_of_three_lt (hp : 3 < ringChar K) : (2 : K) ≠ 0 := by
  intro he
  have hd : ringChar K ∣ 2 :=
    (CharP.cast_eq_zero_iff K (ringChar K) 2).mp (by simpa using he)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem IsAdjointExponential.cubic (hf : IsAdjointExponential X f)
    (hp : 3 < ringChar K) (a : K) (z : Additive (lieKernel H K))
    (hz : ⁅X,⁅X,⁅X,z⁆⁆⁆ = 0) :
    adjoint H K (f a) z = z + a • ⁅X,z⁆ + (a ^ 2 / 2) • ⁅X,⁅X,z⁆⁆ := by
  rw [IsAdjointExponential.apply hf, ← Finset.sum_subset (Finset.range_mono hp.le) (fun i _ hi => ?_)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, mul_one, div_one,
      one_smul, Module.End.one_apply, sq, Module.End.mul_apply, LieAlgebra.ad_apply]
    norm_num
  · have hi' : 3 ≤ i := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi'
    rw [pow_add (LieAlgebra.ad K _ X), Module.End.mul_apply]
    have h3 : (LieAlgebra.ad K _ X ^ 3) z = 0 := by
      rw [pow_succ', Module.End.mul_apply, sq, Module.End.mul_apply,
        LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, hz]
    rw [h3, map_zero, smul_zero]

theorem IsAdjointExponential.triple (hf : IsAdjointExponential X f)
    (hp : 3 < ringChar K) (tr : IsSl2Triple D X Y) (a : K) :
    adjoint H K (f a) X = X ∧
    adjoint H K (f a) D = D - (2 * a) • X ∧
    adjoint H K (f a) Y = Y + a • D - (a ^ 2) • X := by
  have he : ⁅X,D⁆ = -((2 : K) • X) := by rw [← lie_skew, tr.lie_h_e_smul K]
  have h2 := two_ne_zero_of_three_lt hp
  refine ⟨IsAdjointExponential.fixed hf (by omega) a X (lie_self X), ?_, ?_⟩
  · rw [IsAdjointExponential.cubic hf hp a D (by rw [he, lie_neg, lie_smul, lie_self, smul_zero, neg_zero, lie_zero]),
      he, lie_neg, lie_smul, lie_self, smul_zero, neg_zero, smul_zero, add_zero]
    module
  · rw [IsAdjointExponential.cubic hf hp a Y (by rw [tr.lie_e_f, he, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]),
      tr.lie_e_f, he, smul_neg, smul_smul, div_mul_cancel₀ _ h2, sub_eq_add_neg]

theorem adjoint_word_upper (hf : IsAdjointExponential X f) (hg : IsAdjointExponential Y g)
    (hp : 3 < ringChar K) (tr : IsSl2Triple D X Y) (t : Kˣ) :
    adjoint H K (weylWord f g t) X = (-((t : K)⁻¹ ^ 2)) • Y := by
  obtain ⟨hX, hD, hY⟩ := IsAdjointExponential.triple hf hp tr t
  have hX' := (IsAdjointExponential.triple hg hp tr.symm (-(t : K)⁻¹)).2.2
  rw [weylWord, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hX, hX',
    map_sub, map_add, map_smul, map_neg, map_smul, hX, hD, hY]
  have ht := t.ne_zero
  match_scalars <;> field_simp <;> ring

theorem adjoint_word_lower (hf : IsAdjointExponential X f) (hg : IsAdjointExponential Y g)
    (hp : 3 < ringChar K) (tr : IsSl2Triple D X Y) (t : Kˣ) :
    adjoint H K (weylWord f g t) Y = (-((t : K) ^ 2)) • X := by
  have h := adjoint_word_upper hf hg hp tr (-t)
  rw [weylWord_neg hf.1 hg.1, Units.val_neg, inv_neg, neg_sq] at h
  have he := congrArg (fun z => adjoint H K (weylWord f g t) z) h
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    map_smul] at he
  conv => rhs; rw [he, smul_smul]
  have ht := t.ne_zero
  rw [show (-((t : K) ^ 2)) * (-((t : K)⁻¹ ^ 2)) = 1 by field_simp, one_smul]

end TripleAction

section CurveSwap

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  {f g : K → Lie.AffinePoints H K}

theorem IsPolynomialCurve.scale (hf : IsPolynomialCurve f) (c : K) :
    IsPolynomialCurve (fun a => f (c * a)) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨Lie.affineMap H (Polynomial.aeval (Polynomial.C c * Polynomial.X)) p, fun a => ?_⟩
  have he : (Polynomial.aeval a).comp (Polynomial.aeval (Polynomial.C c * Polynomial.X)) =
      Polynomial.aeval (c * a) := by ext; simp
  rw [← Lie.affineMap_comp, he, hp]

theorem IsPolynomialCurve.conjugate (hf : IsPolynomialCurve f) (w : Lie.AffinePoints H K) :
    IsPolynomialCurve (fun a => MulAut.conj w (f a)) := by
  obtain ⟨p, hp⟩ := hf
  let z := Lie.affineMap H (Algebra.ofId K (Polynomial K)) w
  refine ⟨z * p * z⁻¹, fun a => ?_⟩
  have he : (Polynomial.aeval a).comp (Algebra.ofId K (Polynomial K)) = AlgHom.id K K := by
    ext
  have hz : Lie.affineMap H (Polynomial.aeval a) z = w := by
    unfold z
    rw [← Lie.affineMap_comp, he, Lie.affineMap_id]
  rw [map_mul, map_mul, map_inv, hp, hz]
  rfl

variable [IsAffineHom H.X.hom] {X Y D : Additive (lieKernel H K)}

theorem ad_power_intertwine {L : Type u} [LieRing L] [LieAlgebra K L] {X Y : L}
    (σ : K →+* K) (c : K) (T : L →+ L)
    (hs : ∀ a : K, ∀ z, T (a • z) = σ a • T z)
    (hb : ∀ z, T ⁅X,z⁆ = c • ⁅Y,T z⁆)
    (a : K) (z : L) (i : ℕ) :
    T ((a ^ i / (i.factorial : K)) • ((LieAlgebra.ad K _ X ^ i) z)) =
      ((c * σ a) ^ i / (i.factorial : K)) • ((LieAlgebra.ad K _ Y ^ i) (T z)) := by
  have hpow (n : ℕ) : T ((LieAlgebra.ad K _ X ^ n) z) =
      c ^ n • ((LieAlgebra.ad K _ Y ^ n) (T z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, hb, ih, lie_smul,
        smul_smul, pow_succ' c, pow_succ' (LieAlgebra.ad K _ Y),
        Module.End.mul_apply, LieAlgebra.ad_apply]
  rw [hs, hpow, smul_smul, map_div₀, map_pow, map_natCast, mul_pow, div_mul_eq_mul_div,
    mul_comm (σ a ^ i)]

theorem exponential_intertwine (hf : IsAdjointExponential X f)
    (hg : IsAdjointExponential Y g) (σ : K →+* K) (c : K)
    (T : Additive (lieKernel H K) →+ Additive (lieKernel H K))
    (hs : ∀ a : K, ∀ z, T (a • z) = σ a • T z)
    (hb : ∀ z, T ⁅X,z⁆ = c • ⁅Y,T z⁆)
    (a : K) (z : Additive (lieKernel H K)) :
    T (adjoint H K (f a) z) = adjoint H K (g (c * σ a)) (T z) := by
  rw [IsAdjointExponential.apply hf, IsAdjointExponential.apply hg, map_sum]
  exact Finset.sum_congr rfl fun n _ => ad_power_intertwine σ c T hs hb a z n

theorem conjugate_exponential [IsAlgClosed K] (hR : RegularCurveAdRigidityStatement.{u})
    (hH : IsConnectedReductive H) (hp : 3 < ringChar K)
    (hf : IsAdjointExponential X f) (hg : IsAdjointExponential Y g)
    (w : Lie.AffinePoints H K) (c : K) (hw : adjoint H K w X = c • Y) (a : K) :
    MulAut.conj w (f a) = g (c * a) := by
  have : Smooth H.X.hom := hH.smooth
  have he : (fun b => MulAut.conj w (f b)) = fun b => g (c * b) := by
    apply hR K H hH hp _ _ (IsPolynomialCurve.conjugate hf.1.1 w) (IsPolynomialCurve.scale hg.1.1 c)
    · rw [IsAdditiveCurve.zero hf.1, map_one, mul_zero, IsAdditiveCurve.zero hg.1]
    intro b
    apply LinearMap.ext
    intro z
    have hi := exponential_intertwine hf hg (RingHom.id K) c
      (adjoint H K w).toAddMonoidHom (fun r x => map_smul (adjoint H K w) r x)
      (fun x => by
        change adjoint H K w ⁅X,x⁆ = c • ⁅Y,adjoint H K w x⁆
        rw [Lie.adjoint_lie, hw, smul_lie]) b (adjoint H K w⁻¹ z)
    change adjoint H K w (adjoint H K (f b) (adjoint H K w⁻¹ z)) =
      adjoint H K (g (c * b)) (adjoint H K w (adjoint H K w⁻¹ z)) at hi
    rw [← Module.End.mul_apply (adjoint H K w) _ z, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at hi
    rw [MulAut.conj_apply, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact hi
  exact congrFun he a

theorem wordSwap_of_exponentials [IsAlgClosed K] (hR : RegularCurveAdRigidityStatement.{u})
    (hH : IsConnectedReductive H) (hp : 3 < ringChar K)
    (tr : IsSl2Triple D X Y) (hf : IsAdjointExponential X f)
    (hg : IsAdjointExponential Y g) : WordSwap f g where
  upper t a := by
    rw [conjugate_exponential hR hH hp hf hg _ _ (adjoint_word_upper hf hg hp tr t), neg_mul]
  lower t a := by
    rw [conjugate_exponential hR hH hp hg hf _ _ (adjoint_word_lower hf hg hp tr t), neg_mul]

end CurveSwap

end Langlands.Endoscopy.Weighted.GradedNilpotent.AssociatedConstruction
