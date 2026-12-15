import Langlands.KTheory.KummerCharacter
import Mathlib.FieldTheory.KummerExtension

/-! # Norm square classes of Kummer generators -/

noncomputable section
namespace Langlands.KazhdanPatterson.EllipticStar

open _root_.Polynomial KTheory Module
open scoped IntermediateField

variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    {n : ℕ} [NeZero n] {x : Fˣ} {t : Eˣ}

/-- The action on a root gives a binomial of the actual field degree. -/
theorem generator_binomial (hζ : (primitiveRoots n F).Nonempty)
    (ht : (t : E) ^ n = algebraMap F E (x : F)) [IsSplittingField F E (X ^ n - C (x : F))] :
    finrank F E ∣ n ∧ ∃ a : F, (t : E) ^ finrank F E = algebraMap F E a ∧
      F⟮(t : E)⟯ = ⊤ := by
  have hi := kummerCharacter_injective hζ ht
  have hd := Subgroup.card_dvd_of_injective _ hi
  rw [IsGalois.card_aut_eq_finrank, (isPrimitiveRoot_of_mem_primitiveRoots hζ.choose_spec).card_rootsOfUnity] at hd
  have hm : (t : E) ^ finrank F E ∈ (⊥ : IntermediateField F E) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    rw [map_pow, ← div_eq_one_iff_eq (pow_ne_zero _ t.ne_zero), ← div_pow,
      ← algebraMap_kummerCharacter hζ ht, ← map_pow, ← Units.val_pow_eq_pow_val,
      ← Subgroup.coe_pow, ← map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one',
      map_one, Subgroup.coe_one, Units.val_one, map_one]
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hm
  refine ⟨hd, a, ha.symm, ?_⟩
  apply IsGalois.intermediateFieldEquivSubgroup.injective
  rw [map_top, eq_top_iff]
  intro σ hσ
  have hs : σ (t : E) = (t : E) := hσ ⟨_, IntermediateField.mem_adjoin_simple_self F (t : E)⟩
  change σ = 1
  apply hi
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap F E).injective
  rw [algebraMap_kummerCharacter hζ ht, algebraMap_kummerCharacter hζ ht, hs, AlgEquiv.one_apply]

/-- Even-degree correction to the norm of a generator of a radical field. -/
def KummerGeneratorNorm (F E : Type) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (n : ℕ) [NeZero n] : Prop :=
  (primitiveRoots n F).Nonempty → ∀ (x : Fˣ) (t : Eˣ),
    IsSplittingField F E (X ^ n - C (x : F)) → (t : E) ^ n = algebraMap F E (x : F) →
    ∀ m : ℕ, finrank F E = 2 * m → ¬ IsSquare (Algebra.norm F (t : E) * (-1) ^ m)

theorem kummerGeneratorNorm : KummerGeneratorNorm F E n := by
  intro hζ x t hsplit ht m hd
  obtain ⟨hdv, a, ha, hgen⟩ := generator_binomial (t := t) (x := x) hζ ht
  have hir := irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha hgen
  have hmin : minpoly F (t : E) = X ^ finrank F E - C a := by
    symm
    exact minpoly.eq_of_irreducible_of_monic hir (by simp [ha])
      (monic_X_pow_sub_C _ finrank_pos.ne')
  let B := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite F (t : E)) hgen
  have hb : B.gen = (t : E) := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hN := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly B
  rw [hb, ← B.finrank, hmin, coeff_sub, coeff_X_pow, ite_eq_right finrank_pos.ne,
    coeff_C_zero, zero_sub, hd, (even_two_mul m).neg_pow, one_pow, one_mul] at hN
  obtain ⟨j,hj⟩ := hdv
  have hpr := (isPrimitiveRoot_of_mem_primitiveRoots hζ.choose_spec).pow (NeZero.pos n)
    (hj.trans (mul_comm _ _))
  have hneg := (hpr.pow finrank_pos (hd.trans (mul_comm _ _))).eq_neg_one_of_two_right
  have hev : Even (m * (m+1)) := by rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]; omega
  obtain ⟨k,hk⟩ := even_iff_exists_two_mul.mp hev
  let b := (hζ.choose ^ j) ^ k
  have hsq : b ^ 2 = (-1 : F) ^ (m+1) := by
    rw [← hneg, ← pow_mul _ m (m+1), hk, mul_comm 2, pow_mul _ k 2]
  have hb0 : b ≠ 0 := fun h => (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (hsq.symm.trans (by rw [h, zero_pow (by decide)]))
  rintro ⟨u,hu⟩
  apply pow_ne_of_irreducible_X_pow_sub_C hir (show 2 ∣ finrank F E from ⟨_,hd⟩) (by decide) (u / b)
  rw [div_pow, sq u, ← hu, hN, div_eq_iff (pow_ne_zero _ hb0), hsq, pow_succ]
  ring

end Langlands.KazhdanPatterson.EllipticStar
