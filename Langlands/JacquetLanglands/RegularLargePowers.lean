import Langlands.RingTheory.LargePrimePeriod
import Langlands.JacquetLanglands.RegularElliptic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.NumberTheory.LocalField.Basic

/-! # Uniform preservation of regular semisimplicity by large prime powers -/

namespace Langlands.JacquetLanglands

open _root_.Polynomial Module ValuativeRel

variable {F : Type*} [Field F] {r : ℕ}

private theorem splittingDegree_le (P : F[X]) (h : P.Separable) :
    finrank F P.SplittingField ≤ P.natDegree.factorial := by
  have : Fact (Splits (P.map (algebraMap F P.SplittingField))) := ⟨SplittingField.splits P⟩
  have he := Nat.card_le_card_of_injective _ (Gal.galActionHom_injective P P.SplittingField)
  rw [Gal.card_of_separable h, Nat.card_perm, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree h (SplittingField.splits P)] at he
  exact he

private theorem separable_of_card_le {E : Type*} [Field E] [Algebra F E]
    {P : F[X]} (hp : P ≠ 0) (hc : P.natDegree ≤ Fintype.card (P.rootSet E)) :
    P.Separable := by
  classical
  have hle : Fintype.card (P.rootSet E) ≤ (P.map (algebraMap F E)).roots.card := by
    simp only [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    exact Multiset.toFinset_card_le _
  have hge := card_roots' (P.map (algebraMap F E))
  rw [natDegree_map] at hge
  have hs : (P.map (algebraMap F E)).Splits := by
    rw [splits_iff_card_roots, natDegree_map]
    exact le_antisymm hge (hc.trans hle)
  exact (card_rootSet_eq_natDegree_iff_of_splits hp hs).mp (le_antisymm (hle.trans hge) hc)

private theorem mem_rootSet_charpoly {E : Type*} [Field E] [Algebra F E]
    (A : Matrix (Fin r) (Fin r) F) (z : E) :
    z ∈ A.charpoly.rootSet E ↔ z ∈ spectrum E ((algebraMap F E).mapMatrix A) := by
  rw [RingHom.mapMatrix_apply, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    mem_rootSet_of_ne (Matrix.charpoly_monic A).ne_zero, IsRoot.def, eval_map, aeval_def]

private theorem regular_pow_of_injective (x : GeneralLinear r F) (hx : IsRegularSemisimple x)
    (m : ℕ) (hinj : Function.Injective (fun z : x.val.charpoly.SplittingField => z ^ m)) :
    IsRegularSemisimple (x ^ m) := by
  let E := x.val.charpoly.SplittingField
  have hm (z : E) (hz : z ∈ x.val.charpoly.rootSet E) :
      z ^ m ∈ (x ^ m).val.charpoly.rootSet E := by
    rw [mem_rootSet_charpoly, Units.val_pow_eq_pow_val, map_pow]
    exact spectrum.pow_mem_pow _ m ((mem_rootSet_charpoly _ _).mp hz)
  let φ : x.val.charpoly.rootSet E → (x ^ m).val.charpoly.rootSet E :=
    fun z => ⟨z.val ^ m, hm z z.property⟩
  have hi : Function.Injective φ := fun _ _ he => Subtype.ext (hinj (congrArg Subtype.val he))
  apply separable_of_card_le (E := E) (Matrix.charpoly_monic _).ne_zero
  have hc := Fintype.card_le_of_injective φ hi
  rw [card_rootSet_eq_natDegree (show x.val.charpoly.Separable from hx)
    (SplittingField.splits _), Matrix.charpoly_natDegree_eq_dim] at hc
  rwa [Matrix.charpoly_natDegree_eq_dim]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A common bound for injectivity on `GL_r` and on all splitting fields
of degree-`r` separable polynomials. -/
noncomputable def glPowerBound (F : Type*) [Field F] [ValuativeRel F] (r : ℕ) : ℕ :=
  largePrimePeriodBound 𝓀[F] (max (r * r) r.factorial)

variable {p : ℕ} [hp : Fact p.Prime]

theorem gl_injective_large_pow (h : glPowerBound F r < p) (n : ℕ) :
    Function.Injective (fun x : GeneralLinear r F => x ^ (p ^ n)) := by
  apply injective_large_prime_pow (IsLocalRing.residue 𝒪[F]) h (F := F)
  simp [Module.finrank_matrix]

theorem regular_large_pow (h : glPowerBound F r < p) (x : GeneralLinear r F)
    (hx : IsRegularSemisimple x) (n : ℕ) : IsRegularSemisimple (x ^ (p ^ n)) := by
  let E := x.val.charpoly.SplittingField
  have hd : finrank F E ≤ max (r * r) r.factorial := by
    have hl := splittingDegree_le x.val.charpoly hx
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hl
    exact hl.trans (le_max_right _ _)
  have hi := injective_large_prime_pow (IsLocalRing.residue 𝒪[F]) h hd n
  apply regular_pow_of_injective x hx
  intro a b he
  change a ^ (p ^ n) = b ^ (p ^ n) at he
  have hpos := (pow_pos hp.out.pos n).ne'
  by_cases ha : a = 0
  · rw [ha, zero_pow hpos] at he
    exact ha.trans (eq_zero_of_pow_eq_zero he.symm).symm
  have hb : b ≠ 0 := fun hb => pow_ne_zero (p ^ n) ha (he.trans (by rw [hb, zero_pow hpos]))
  exact congrArg Units.val (hi (show (Units.mk0 a ha) ^ (p ^ n) = (Units.mk0 b hb) ^ (p ^ n)
    from Units.ext (by simpa using he)))

/-- For a central cover with kernel killed by `e`, exclude also the primes dividing `e`. -/
theorem cover_injective_large_pow {G : Type*} [Group G] (π : G →* GeneralLinear r F)
    (hc : π.ker ≤ Subgroup.center G) {e : ℕ} (he : ∀ z ∈ π.ker, z ^ e = 1)
    (h : glPowerBound F r < p) (hpe : p.Coprime e) (n : ℕ) :
    Function.Injective (fun x : G => x ^ (p ^ n)) := by
  intro x y heq
  change x ^ (p ^ n) = y ^ (p ^ n) at heq
  have hxy : π x = π y := gl_injective_large_pow h n (by
    simpa only [map_pow] using congrArg π heq)
  have hk : x * y⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  have hcom : Commute (x * y⁻¹) y := (Subgroup.mem_center_iff.mp (hc hk) y).symm
  have hz : (x * y⁻¹) ^ (p ^ n) = 1 := by
    apply mul_right_cancel (b := y ^ (p ^ n))
    rw [← hcom.mul_pow, inv_mul_cancel_right, one_mul, heq]
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz) (orderOf_dvd_of_pow_eq_one (he _ hk))
  rw [(hpe.pow_left n).gcd_eq_one] at ho
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho))

end Langlands.JacquetLanglands
