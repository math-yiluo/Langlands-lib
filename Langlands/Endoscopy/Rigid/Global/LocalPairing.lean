import Langlands.Endoscopy.Rigid.Global.Characters

/-! # Evaluation of the local augmentation characters

The pairing dualizes the restriction in Kaletha, *Global rigid inner forms*,
§3.3, using the finite local quotients and transition maps of *Rigid inner
forms of real and p-adic groups*, (3.1)–(3.2).
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

namespace Numerator

/-- `a ↦ a/n` modulo `ℤ`. -/
def fraction (n : ℕ+) : ℕ →+ AddCircle (1 : ℚ) where
  toFun a := ↑((a : ℚ) / (n : ℕ))
  map_zero' := by simp
  map_add' a b := by rw [Nat.cast_add, add_div, AddCircle.coe_add]

private theorem exists_fraction {n : ℕ+} {q : AddCircle (1 : ℚ)} (hq : (n : ℕ) • q = 0) :
    ∃ a, fraction n a = q := by
  have : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  obtain ⟨a, _, ha⟩ := (AddCircle.nsmul_eq_zero_iff n.pos).mp hq
  rw [mul_one] at ha
  exact ⟨a, ha⟩

open Classical in
/-- A numerator representing an `n`-torsion class, with default zero elsewhere. -/
def num (n : ℕ+) (q : AddCircle (1 : ℚ)) : ℕ :=
  if h : (n : ℕ) • q = 0 then (exists_fraction h).choose else 0

theorem fraction_num {n : ℕ+} {q : AddCircle (1 : ℚ)} (hq : (n : ℕ) • q = 0) :
    fraction n (num n q) = q := by
  rw [num, dite_eq_left hq]
  exact (exists_fraction hq).choose_spec

/-- The value on an `n`-th root of unity does not depend on the numerator. -/
theorem pow_eq {A : Type*} [Group A] {x : A} {n : ℕ+} (hx : x ^ (n : ℕ) = 1)
    {a b : ℕ} (h : fraction n a = fraction n b) : x ^ a = x ^ b := by
  have hn : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  change (↑((a : ℚ) / (n : ℕ)) : AddCircle (1 : ℚ)) = ↑((b : ℚ) / (n : ℕ)) at h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_div, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨z, hz⟩ := h
  rw [zsmul_eq_mul, mul_one, eq_div_iff hn] at hz
  have he : (a : ℤ) - b = (n : ℕ) * z := by
    rw [mul_comm]
    exact_mod_cast hz.symm
  rw [← zpow_natCast, ← zpow_natCast, ← div_eq_one, div_eq_mul_inv, ← zpow_sub, he, zpow_mul,
    zpow_natCast, hx, one_zpow]

theorem fraction_scale {n m : ℕ+} (h : (n : ℕ) ∣ (m : ℕ)) (a : ℕ) :
    fraction m (((m : ℕ) / (n : ℕ)) * a) = fraction n a := by
  have hn : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  have hm : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.pos.ne'
  change (↑((↑(((m : ℕ) / (n : ℕ)) * a) : ℚ) / (m : ℕ)) : AddCircle (1 : ℚ)) = _
  change _ = (↑((a : ℚ) / (n : ℕ)) : AddCircle (1 : ℚ))
  apply congrArg (fun x : ℚ => (x : AddCircle (1 : ℚ)))
  rw [Nat.cast_mul, div_eq_div_iff hm hn, mul_right_comm, ← Nat.cast_mul,
    Nat.div_mul_cancel h, mul_comm]

end Numerator

open Numerator

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L] {a b : Level K L}

/-- Character of the product of roots of unity before the diagonal quotient. -/
def evalR (χ : augmentation a) : levelR a →* Lˣ where
  toFun f := ∏ τ, f.val τ ^ num a.order (χ.val τ)
  map_one' := Finset.prod_eq_one fun _ _ => one_pow _
  map_mul' f g := by
    change ∏ τ, (f.val τ * g.val τ) ^ num a.order (χ.val τ) = _
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => mul_pow _ _ _

/-- The augmentation condition makes the character trivial on the diagonal. -/
def evalU (χ : augmentation a) : LevelU a →* Lˣ :=
  QuotientGroup.lift _ (evalR χ) (by
    rintro f ⟨c, hc, hf⟩
    change ∏ τ, f.val τ ^ num a.order (χ.val τ) = 1
    have hf' : ∀ τ, f.val τ = c := hf
    simp only [hf', Finset.prod_pow_eq_pow_sum]
    refine (pow_eq hc (b := 0) ?_).trans (pow_zero _)
    rw [map_sum, map_zero]
    exact (Finset.sum_congr rfl fun τ _ => fraction_num (χ.property.1 τ)).trans χ.property.2)

theorem evalU_mk (χ : augmentation a) (f : levelR a) :
    evalU χ (QuotientGroup.mk f) = ∏ τ, f.val τ ^ num a.order (χ.val τ) := rfl

theorem evalU_add (χ ψ : augmentation a) (x : LevelU a) :
    evalU (χ + ψ) x = evalU χ x * evalU ψ x := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  rw [evalU_mk, evalU_mk, evalU_mk, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro τ _
  rw [← pow_add]
  apply pow_eq (f.property τ)
  rw [map_add, fraction_num ((χ + ψ).property.1 τ), fraction_num (χ.property.1 τ),
    fraction_num (ψ.property.1 τ)]
  rfl

theorem evalU_zero (x : LevelU a) : evalU 0 x = 1 := by
  have h := evalU_add 0 0 x
  rw [add_zero] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

theorem evalU_transition (h : a ≤ b) (χ : augmentation a) (x : LevelU b) :
    evalU χ (transitionU h x) = evalU (localInflate h χ) x := by
  classical
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  change evalU χ (QuotientGroup.mk (transitionR h f)) = _
  rw [evalU_mk, evalU_mk, ← Finset.prod_fiberwise Finset.univ (quotMap h)
    (fun τ => f.val τ ^ num b.order ((localInflate h χ).val τ))]
  apply Finset.prod_congr rfl
  intro τ _
  change (transitionMaps h f.val τ) ^ _ = _
  rw [transitionMaps_apply, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro ρ hρ
  rw [← pow_mul]
  apply pow_eq (f.property ρ)
  rw [fraction_scale h.2, fraction_num (χ.property.1 τ),
    fraction_num ((localInflate h χ).property.1 ρ)]
  exact congrArg χ.val ((mem_fibre h τ ρ).mp hρ).symm

theorem evalU_smul (σ : Gal(L/K)) {χ ψ : augmentation a}
    (h : ∀ τ, ψ.val τ = χ.val (σ • τ)) (x : LevelU a) :
    evalU χ (σ • x) = Units.map (σ : L →* L) (evalU ψ x) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  change evalU χ (QuotientGroup.mk (levelRAction a σ f)) = _
  rw [evalU_mk, evalU_mk, map_prod]
  apply Fintype.prod_equiv (MulAction.toPerm σ⁻¹)
  intro τ
  change (σ • f.val) τ ^ num a.order (χ.val τ) =
    Units.map (σ : L →* L) (f.val (σ⁻¹ • τ) ^ num a.order (ψ.val (σ⁻¹ • τ)))
  rw [LevelMaps.smul_apply, h, smul_inv_smul, map_pow]

end Langlands.Endoscopy.Rigid.Global
