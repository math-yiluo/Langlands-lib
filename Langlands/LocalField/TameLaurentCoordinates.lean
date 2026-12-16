import Langlands.LocalField.TameLaurent
import WeilConjectures.FieldTheory.TameLaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Realizing a tame extension by a change of parameter -/

noncomputable section

open Module PowerSeries

namespace Langlands.LocalField.TameLaurent

universe u v

section Expansion

variable {K : Type u} [Field K] {e : ℕ}

/-- Extract one residue class of coefficients from an expanded sum. -/
theorem coeff_expand_sum (he : e ≠ 0) (f : Fin e → PowerSeries K) (i : Fin e) (m : ℕ) :
    coeff (e * m + i.val) (∑ j, expand e he (f j) * X ^ j.val) = coeff m (f i) := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow, coeff_expand_mul]
  · intro j _ hji
    rw [coeff_mul_X_pow']
    split
    · rename_i hj
      apply coeff_expand_of_not_dvd
      rintro ⟨k, hk⟩
      have eq : e * m + i.val = e * k + j.val := by omega
      have hmod := congrArg (· % e) eq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt,
        Nat.mod_eq_of_lt j.isLt] at hmod
      exact hji (Fin.ext hmod.symm)
    · rfl
  · simp

/-- Group a power series by exponents modulo `e`. -/
theorem exists_expand_sum (he : e ≠ 0) (a : PowerSeries K) :
    ∃ f : Fin e → PowerSeries K, (∑ i, expand e he (f i) * X ^ i.val) = a := by
  let f : Fin e → PowerSeries K := fun i => mk fun m => coeff (e * m + i.val) a
  refine ⟨f, ?_⟩
  ext n
  let i : Fin e := ⟨n % e, Nat.mod_lt n (Nat.pos_of_ne_zero he)⟩
  have h : e * (n / e) + i.val = n := Nat.div_add_mod n e
  conv_lhs => arg 1; rw [← h]
  rw [coeff_expand_sum]
  simp only [f, coeff_mk, h]

end Expansion

section Extension

variable (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]

local notation "R" => PowerSeries K
local notation "F" => LaurentSeries K
local notation "d" => finrank (LaurentSeries K) L

/-- Pass through a field in the universe of the constants to extract the root. -/
theorem exists_root [IsAlgClosed K] (he : (d : K) ≠ 0) :
    ∃ x : L, x ^ d = algebraMap R L X ∧ IntermediateField.adjoin F {x} = ⊤ := by
  let f : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let b := f.equivFieldRange
  have hd := b.toLinearEquiv.finrank_eq
  let : FiniteDimensional F f.fieldRange := b.toLinearEquiv.finiteDimensional
  obtain ⟨z, hz, _⟩ := exists_pow_finrank_eq_X_and_adjoin_eq_top
    (K := K) («F» := F) (L := f.fieldRange) (by rwa [← hd])
  have hx : b.symm z ^ d = algebraMap R L X := by
    rw [← map_pow, hd, hz]
    exact (b.symm.restrictScalars R).commutes X
  refine ⟨b.symm z, hx, IntermediateField.eq_of_le_of_finrank_eq le_top ?_⟩
  rw [finrank_adjoin_of_pow_eq_X finrank_pos.ne' hx, IntermediateField.finrank_top']

private theorem extend_root {A : Type*} [Field A] (j : F →+* A) (y : A)
    (hy : y ^ d = j (algebraMap R F X)) (x : L)
    (hx : x ^ d = algebraMap R L X) (hgen : IntermediateField.adjoin F {x} = ⊤) :
    ∃ f : L →+* A, f x = y ∧ ∀ a : F, f (algebraMap F L a) = j a := by
  let := j.toAlgebra
  let b := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral x) hgen
  have hb : b.gen = x := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  let p : Polynomial F := Polynomial.X ^ d - Polynomial.C (algebraMap R F X)
  have hmin : minpoly F b.gen = p := by
    symm
    apply minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_X_of_ne_zero finrank_pos.ne')
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hb, hx,
        ← IsScalarTower.algebraMap_apply, sub_self]
    · exact Polynomial.monic_X_pow_sub_C _ finrank_pos.ne'
  have hroot : Polynomial.aeval y (minpoly F b.gen) = 0 := by
    rw [hmin]
    unfold p
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hy]
    exact sub_self _
  exact ⟨(b.lift y hroot).toRingHom, hb ▸ b.lift_gen y hroot, (b.lift y hroot).commutes⟩

private theorem exists_field_map (x : L) (hx : x ^ d = algebraMap R L X)
    (hgen : IntermediateField.adjoin F {x} = ⊤) :
    ∃ f : L →+* F, f x = algebraMap R F X ∧ ∀ a : R,
      f (algebraMap R L a) = algebraMap R F (expand d finrank_pos.ne' a) := by
  let j : R →+* F := (algebraMap R F).comp (expand d finrank_pos.ne').toRingHom
  have hinj : Function.Injective j := by
    intro a b h
    have hab : expand d finrank_pos.ne' a = expand d finrank_pos.ne' b :=
      IsFractionRing.injective R F h
    ext n
    simpa only [coeff_expand_mul] using congrArg (coeff (d * n)) hab
  let j' : F →+* F := IsFractionRing.lift hinj
  have hj (a : R) : j' (algebraMap R F a) = algebraMap R F (expand d finrank_pos.ne' a) :=
    IsFractionRing.lift_algebraMap hinj a
  obtain ⟨f, hfx, hf⟩ := extend_root K L j' (algebraMap R F X)
    (by rw [hj, expand_X, map_pow]) x hx hgen
  refine ⟨f, hfx, fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply R F L, hf, hj]

local notation "S" => integralClosure (PowerSeries K) L

variable {K L}

omit [IsScalarTower R F L] in
private theorem exists_basis (x : L) (hx : x ^ d = algebraMap R L X)
    (f : L →+* F) (hfx : f x = algebraMap R F X)
    (hf : ∀ a : R, f (algebraMap R L a) = algebraMap R F (expand d finrank_pos.ne' a)) :
    (∃ B : Basis (Fin d) R S, ∀ i, (B i).val = x ^ i.val) ∧
    (∃ ψ : S ≃+* R, ∀ a, algebraMap R F (ψ a) = f a.val) := by
  have hxi : IsIntegral R x := IsIntegral.of_pow finrank_pos (hx.symm ▸ isIntegral_algebraMap)
  let v : Fin d → S := fun i => ⟨x ^ i.val, hxi.pow i.val⟩
  let g : S →+* F := f.comp (Subalgebra.val S).toRingHom
  have hg : Function.Injective g := f.injective.comp Subtype.val_injective
  have hsum (a : Fin d → R) : g (∑ i, a i • v i) =
      algebraMap R F (∑ i, expand d finrank_pos.ne' (a i) * X ^ i.val) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change f (a i • (x ^ i.val)) = _
    rw [Algebra.smul_def, map_mul, hf, map_pow, hfx, map_mul, map_pow]
  have hpre (b : R) : ∃ a : Fin d → R, g (∑ i, a i • v i) = algebraMap R F b := by
    obtain ⟨a, ha⟩ := exists_expand_sum (show d ≠ 0 from finrank_pos.ne') b
    exact ⟨a, (hsum a).trans (congrArg _ ha)⟩
  have hint (b : S) : ∃ a : R, algebraMap R F a = g b := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    exact IsIntegral.map_of_comp_eq (expand d finrank_pos.ne').toRingHom f
      (RingHom.ext fun a => (hf a).symm) b.property
  have hli : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have hzero := hsum a
    rw [ha, map_zero, ← map_zero (algebraMap R F)] at hzero
    have h := IsFractionRing.injective R F hzero
    ext n
    rw [← coeff_expand_sum finrank_pos.ne' a i n, ← h, map_zero, map_zero]
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro b _
    obtain ⟨y, hy⟩ := hint b
    obtain ⟨a, ha⟩ := hpre y
    exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨a, hg (ha.trans hy)⟩
  refine ⟨⟨Basis.mk hli hsp, fun i => by rw [Basis.mk_apply]⟩, ?_⟩
  choose ψ hψ using hint
  have hi := IsFractionRing.injective R F
  let φ : S →+* R :=
    { toFun := ψ
      map_zero' := hi (by rw [hψ, map_zero, map_zero])
      map_one' := hi (by rw [hψ, map_one, map_one])
      map_add' := fun a b => hi (by rw [hψ, map_add, map_add, hψ, hψ])
      map_mul' := fun a b => hi (by rw [hψ, map_mul, map_mul, hψ, hψ]) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b h
      exact hg ((hψ a).symm.trans ((congrArg (algebraMap R F) h).trans (hψ b)))
    · intro b
      obtain ⟨a, ha⟩ := hpre b
      exact ⟨_, hi ((hψ _).trans ha)⟩
  exact ⟨RingEquiv.ofBijective φ hbij, hψ⟩

/-- The integral coordinates of a base series are given by expansion. -/
theorem Coordinates.integerEquiv_base (c : Coordinates K L) (a : R) :
    c.integerEquiv (algebraMap R S a) = expand d finrank_pos.ne' a := by
  apply IsFractionRing.injective R F
  rw [c.integer_map]
  exact c.base_map a

/-- Constants are unchanged in integral coordinates. -/
theorem Coordinates.integerEquiv_C (c : Coordinates K L) (z : K) :
    c.integerEquiv (algebraMap R S (C z)) = C z := by
  rw [c.integerEquiv_base, expand_C]

/-- The chosen root is integral. -/
theorem Coordinates.integral_u (c : Coordinates K L) : IsIntegral R c.u := by
  apply IsIntegral.of_pow (show 0 < d from finrank_pos)
  rw [c.pow_eq]
  exact isIntegral_algebraMap

/-- The chosen root is the variable of the integral coordinate ring. -/
theorem Coordinates.integerEquiv_u (c : Coordinates K L) :
    c.integerEquiv ⟨c.u, c.integral_u⟩ = X := by
  apply IsFractionRing.injective R F
  rw [c.integer_map]
  exact c.map_u

end Extension

/-- Realize the tame extension and its normalization simultaneously. -/
theorem coordinates (K : Type u) (L : Type v) [Field K] [IsAlgClosed K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (he : (finrank (LaurentSeries K) L : K) ≠ 0) : CoordinatesStatement K L he := by
  obtain ⟨x, hx, hgen⟩ := exists_root K L he
  obtain ⟨f, hfx, hf⟩ := exists_field_map K L x hx hgen
  obtain ⟨⟨B, hB⟩, ψ, hψ⟩ := exists_basis x hx f hfx hf
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (PowerSeries K) y
    obtain ⟨a', rfl⟩ := ψ.surjective a
    obtain ⟨b', rfl⟩ := ψ.surjective b
    exact ⟨a'.val / b'.val, by rw [map_div₀, hψ, hψ]⟩
  exact ⟨⟨x, hx, hgen, RingEquiv.ofBijective f ⟨f.injective, hsurj⟩, hfx, hf, ψ, hψ, B, hB⟩⟩

end Langlands.LocalField.TameLaurent
