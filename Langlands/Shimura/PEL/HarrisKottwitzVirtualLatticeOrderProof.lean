import Langlands.Shimura.PEL.HarrisKottwitzVirtualLatticeOrder
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittValuation
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Even order of the determinant on a quadratic lattice -/

noncomputable section
open Module
open scoped TensorProduct nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace QuadraticLattice

variable {p : ℕ} [hp : Fact p.Prime] {t d : ℤ}
  (hroot : ∀ a : ZMod p, a ^ 2 - t * a + d ≠ 0)
  {A : Type*} [AddCommGroup A] (F : End ℤ A)
  (he : ∀ y : A, F (F y) - t • F y + d • y = 0)

include he in
private theorem quotient_equation (S : Submodule ℤ A) (hs : S ≤ S.comap F) :
    let G := S.mapQ S F hs
    ∀ y, G (G y) - t • G y + d • y = 0 := by
  intro G y
  obtain ⟨z,rfl⟩ := S.mkQ_surjective y
  change S.mkQ (F (F z)) - t • S.mkQ (F z) + d • S.mkQ z = 0
  rw [← map_zsmul S.mkQ, ← map_zsmul S.mkQ, ← map_sub, ← map_add, he, map_zero]

include hroot he in
private theorem plane [Finite A] (hd : p ∣ Nat.card A) :
    ∃ S : Submodule ℤ A, S ≤ S.comap F ∧ Nat.card S = p * p := by
  obtain ⟨y,hy⟩ := exists_prime_addOrderOf_dvd_card' p hd
  let g : {g : ℤ →+ A // g p = 0} := ⟨zmultiplesHom A y, by
    change (p : ℤ) • y = 0
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hy]⟩
  let i := (ZMod.lift p g).toIntLinearMap
  have hi : Function.Injective i := by
    apply (ZMod.lift_injective p (f := g)).mpr
    intro n hn
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hy, addOrderOf_dvd_iff_zsmul_eq_zero]
    exact hn
  let P := i.coprod (F.comp i)
  have hinj : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    rintro ⟨a,b⟩ h
    change i a + F (i b) = 0 at h
    by_cases hb : b = 0
    · subst b
      simp only [map_zero, add_zero] at h
      exact Prod.ext (hi (h.trans (map_zero i).symm)) rfl
    let c := -a / b
    have hc : F (i b) = i (c * b) := by
      rw [div_mul_cancel₀ (-a) hb, map_neg]
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
    have hc' : F (i (c * b)) = i (c * (c * b)) := by
      obtain ⟨n,hn⟩ := ZMod.intCast_surjective c
      have hmul (z : ZMod p) : i (c * z) = n • i z := by rw [← hn, ← zsmul_eq_mul, map_zsmul]
      rw [hmul (c * b), hmul, map_zsmul, hc, hmul]
    have hz : (c ^ 2 - t * c + d) * b = 0 := by
      apply hi
      rw [add_mul, sub_mul, sq, mul_assoc, mul_assoc, ← zsmul_eq_mul, ← zsmul_eq_mul,
        map_add, map_sub, map_zsmul, map_zsmul, ← hc', ← hc]
      exact (he _).trans (map_zero i).symm
    exact ((mul_ne_zero (hroot c) hb) hz).elim
  refine ⟨LinearMap.range P, ?_, ?_⟩
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    refine ⟨(-d • b, a + t • b), ?_⟩
    change i (-d • b) + F (i (a + t • b)) = F (i a + F (i b))
    rw [map_zsmul, map_add, map_zsmul, map_add, map_zsmul, map_add, neg_smul,
      sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left (he (i b)))]
    abel
  · rw [← Nat.card_congr (LinearEquiv.ofInjective P hinj).toEquiv, Nat.card_prod, Nat.card_zmod]

include hroot he in
private theorem even_index [Finite A] : Even ((Nat.card A).factorization p) := by
  induction hn : Nat.card A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨S,hs,hc⟩ := plane hroot F he (hn.symm ▸ hd)
      have hcard := S.card_eq_card_quotient_mul_card
      rw [hn,hc] at hcard
      let : Finite (A ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
      have hpos : 0 < Nat.card (A ⧸ S) := Nat.card_pos
      have hlt : Nat.card (A ⧸ S) < n := by
        rw [hcard]
        exact lt_mul_of_one_lt_left hpos (one_lt_mul_of_lt_of_le hp.out.one_lt hp.out.one_lt.le)
      have H := ih _ hlt (S.mapQ S F hs) (quotient_equation F he S hs) rfl
      rw [hcard, Nat.factorization_mul (mul_ne_zero hp.out.ne_zero hp.out.ne_zero) hpos.ne',
        Nat.factorization_mul hp.out.ne_zero hp.out.ne_zero, Finsupp.add_apply, Finsupp.add_apply]
      exact (Even.add_self _).add H
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Even.zero

section
open KottwitzLocal IsDedekindDomain
open scoped WithZero
open private val_unit_nat rationalPrimePlace_valuation_prime from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualWittValuation
attribute [local instance 2500] HeightOneSpectrum.instAlgebraAdicCompletion

local notation "K" => BaseField p
local notation "ν" => (Valued.v : Valuation K ℤᵐ⁰)

private theorem order_int (z : ℤ) (hz : z ≠ 0) :
    -WithZero.log (ν (z : K)) = ↑(z.natAbs.factorization p) := by
  have hv : ν (z : K) = ν (z.natAbs : K) := by
    cases z with
    | ofNat n => simp
    | negSucc n => rw [Int.cast_negSucc, Valuation.map_neg]; simp
  rw [hv]
  obtain ⟨n,m,hm,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hz) p hp.out.ne_one
  have hm' : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  rw [h, Nat.factorization_mul (pow_ne_zero n hp.out.ne_zero) hm', Finsupp.add_apply,
    Nat.factorization_pow_self hp.out, Nat.factorization_eq_zero_of_not_dvd hm, add_zero,
    Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, rationalPrimePlace_valuation_prime,
    val_unit_nat p ν (rationalPrimePlace_valuation_prime p) m hm, mul_one,
    WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, mul_neg_one, neg_neg]

private theorem even_order {z n : ℤ} {D : ℚ} {m : ℕ} (hD : D ≠ 0) (hn : n ≠ 0)
    (heq : (z : ℚ) = (n : ℚ) ^ (m + m) * D)
    (hz : Even (z.natAbs.factorization p)) : Even (rationalOrder p (Units.mk0 D hD)) := by
  have hz0 : z ≠ 0 := by
    exact_mod_cast show (z : ℚ) ≠ 0 from heq ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hn)) hD
  have ho := order_int (p := p) z hz0
  have h := congrArg (algebraMap ℚ K) heq
  rw [map_intCast, map_mul, map_pow, map_intCast] at h
  rw [h, map_mul, WithZero.log_mul ((ν).ne_zero_iff.mpr (pow_ne_zero _ (Int.cast_ne_zero.mpr hn)))
    ((ν).ne_zero_iff.mpr ((map_ne_zero _).mpr hD)), map_pow, WithZero.log_pow,
    add_smul, neg_add, neg_add] at ho
  change Even (-WithZero.log (ν (algebraMap ℚ K D)))
  rw [eq_sub_of_add_eq' ho]
  exact (hz.map (Nat.castRingHom ℤ)).sub (Even.add_self _)

end

include hroot in
private theorem irrational {L : Type*} [Field L] [CharZero L] (x : L)
    (hx : x ^ 2 - t * x + d = 0) (q : ℚ) (hq : algebraMap ℚ L q = x) : False := by
  have hq' : q ^ 2 - t * q + d = 0 := by
    apply (algebraMap ℚ L).injective
    rw [map_add, map_sub, map_pow, map_mul, map_intCast, map_intCast, hq, hx, map_zero]
  have hi : IsIntegral ℤ q := by
    refine ⟨Polynomial.X ^ 2 - (Polynomial.C t * Polynomial.X - Polynomial.C d),
      Polynomial.monic_X_pow_sub ?_, ?_⟩
    · apply (Polynomial.degree_sub_le _ _).trans_lt
      apply max_lt
      · apply (Polynomial.degree_C_mul_X_le _).trans_lt
        norm_num
      · apply Polynomial.degree_C_le.trans_lt
        norm_num
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [eq_intCast]
      linear_combination hq'
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hz, eq_intCast] at hq'
  have hz' : z ^ 2 - t * z + d = 0 := by exact_mod_cast hq'
  exact hroot z (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hz')

variable {I Λ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Λ]

private theorem det_clear (w : Basis I ℤ Λ) (B : Basis I ℚ (ℚ ⊗[ℤ] Λ)) (n : ℤ)
    (v : I → Λ) (hv : ∀ i, (1 : ℚ) ⊗ₜ[ℤ] v i = n • B i) :
    (w.det v : ℚ) = (n : ℚ) ^ Fintype.card I * (w.baseChange ℚ).det B := by
  have hm : (Int.castRingHom ℚ).mapMatrix (w.toMatrix v) =
      (n : ℚ) • (w.baseChange ℚ).toMatrix B := by
    ext i j
    have h := congrArg (fun z => (w.baseChange ℚ).repr z i) (hv j)
    change ((w.repr (v j) i : ℤ) : ℚ) = (n : ℚ) * (w.baseChange ℚ).repr (B j) i
    simpa only [Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one, map_zsmul,
      Finsupp.smul_apply] using h
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_smul, ← hm, ← RingHom.map_det]
  rfl

omit [DecidableEq I] [Fintype I] in
private theorem independent (B : Basis I ℚ (ℚ ⊗[ℤ] Λ)) (n : ℤ) (hn : n ≠ 0)
    (v : I → Λ) (hv : ∀ i, (1 : ℚ) ⊗ₜ[ℤ] v i = n • B i) : LinearIndependent ℤ v := by
  apply LinearIndependent.of_comp (TensorProduct.mk ℤ ℚ Λ 1)
  have eq : (TensorProduct.mk ℤ ℚ Λ 1) ∘ v = fun i => (n : ℚ) • B i := by
    ext i
    rw [Int.cast_smul_eq_zsmul]
    exact hv i
  rw [eq]
  apply LinearIndependent.restrict_scalars (K := ℚ)
  · simpa only [zsmul_eq_mul, mul_one] using (Int.cast_injective (α := ℚ))
  · exact B.linearIndependent.units_smul (fun _ => Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn))

include hroot he in
private theorem even_det (w : Basis (I ⊕ I) ℤ A) (v : I ⊕ I → A) (hv : LinearIndependent ℤ v)
    (hf : ∀ i, F (v (.inl i)) = v (.inr i)) (hz : w.det v ≠ 0) :
    Even ((w.det v).natAbs.factorization p) := by
  let S := Submodule.span ℤ (Set.range v)
  have hS : S ≤ S.comap F := by
    apply Submodule.span_le.mpr
    have mem (i) : v i ∈ S := Submodule.subset_span (Set.mem_range_self _)
    rintro _ ⟨i,rfl⟩
    change F (v i) ∈ S
    cases i with
    | inl i => rw [hf]; exact mem _
    | inr i =>
      rw [← hf, sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left (he _))]
      exact S.add_mem (S.neg_mem (S.smul_mem _ (mem _))) (S.smul_mem _ (by rw [hf]; exact mem _))
  let : Module.Free ℤ A := Module.Free.of_basis w
  let : Module.Finite ℤ A := Module.Finite.of_basis w
  have hcard : (w.det v).natAbs = Nat.card (A ⧸ S) := by
    convert! Submodule.natAbs_det_basis_change w S (Basis.span hv) using 3
    ext i
    change v i = ((Basis.span hv i).val)
    rw [Basis.span_apply]
  let : Finite (A ⧸ S) := Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.mpr hz)
  rw [hcard]
  exact even_index hroot (S.mapQ S F hS) (quotient_equation F he S hS)

end QuadraticLattice

open QuadraticLattice

/-- Clearing denominators and removing quadratic planes from the finite quotient
preserves the parity of the order. -/
theorem quadraticLatticeOrder : QuadraticLatticeOrderStatement := by
  intro p hp L V Λ I _ _ _ _ _ _ _ _ _ _ x t d hx hroot e hstable b w
  let B := (CrystalPeriod.quadraticBasis b x (irrational hroot x hx)).map e
  have hB : ⇑B = e ∘ Sum.elim b (fun i => x • b i) := by
    funext i
    rw [Basis.map_apply, CrystalPeriod.quadraticBasis_apply]
    rfl
  let D := (w.baseChange ℚ).det B
  have hD : D ≠ 0 := ((w.baseChange ℚ).isUnit_det B).ne_zero
  rw [← hB]
  refine ⟨hD, ?_⟩
  let : Module.Free ℤ Λ := Module.Free.of_basis w
  let j := TensorProduct.mk ℤ ℚ Λ 1
  let i : Λ →ₗ[ℤ] V := (e.symm.restrictScalars ℤ).toLinearMap.comp j
  have hi : Function.Injective i :=
    e.symm.injective.comp (Module.Flat.tensorProduct_mk_injective ℤ Λ ℚ)
  choose f hf using hstable
  have hfi (y) : i (f y) = x • i y := by
    change e.symm ((1 : ℚ) ⊗ₜ[ℤ] f y) = _
    rw [← hf, e.symm_apply_apply]
    rfl
  let F : End ℤ Λ := {
    toFun := f
    map_add' := fun y z => hi (by rw [hfi, map_add, smul_add, map_add, hfi, hfi])
    map_smul' := fun a y => hi (by
      simp only [RingHom.id_apply, hfi, map_zsmul]
      exact smul_comm _ _ _) }
  have hF (y) : i (F y) = x • i y := hfi _
  have he (y : Λ) : F (F y) - t • F y + d • y = 0 := by
    apply hi
    rw [map_add, map_sub, map_zsmul, map_zsmul, hF, hF, map_zero, ← mul_smul,
      ← Int.cast_smul_eq_zsmul L t, ← mul_smul, ← Int.cast_smul_eq_zsmul L d,
      ← sub_smul, ← add_smul, ← sq, hx, zero_smul]
  obtain ⟨n,hn⟩ := IsLocalizedModule.exist_integer_multiples_of_finite ℤ⁰ j B
  have hn0 : (n : ℤ) ≠ 0 := nonZeroDivisors.ne_zero n.property
  change ∀ a, ∃ v : Λ, (1 : ℚ) ⊗ₜ[ℤ] v = (n : ℤ) • B a at hn
  choose v hv using hn
  have hf' (a) : F (v (Sum.inl a)) = v (Sum.inr a) := by
    apply hi
    rw [hF]
    change x • e.symm ((1 : ℚ) ⊗ₜ[ℤ] v _) = e.symm ((1 : ℚ) ⊗ₜ[ℤ] v _)
    rw [hv, hv, hB]
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, map_zsmul,
      LinearEquiv.symm_apply_apply]
    exact smul_comm _ _ _
  have hdet := det_clear w B n v hv
  rw [Fintype.card_sum] at hdet
  have hz : w.det v ≠ 0 := by
    exact_mod_cast show (w.det v : ℚ) ≠ 0 from hdet ▸
      mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hn0)) hD
  exact even_order hD hn0 hdet
    (even_det hroot F he w v (independent B n hn0 v hv) hf' hz)

end Langlands.Shimura.PEL.KottwitzPointCount
