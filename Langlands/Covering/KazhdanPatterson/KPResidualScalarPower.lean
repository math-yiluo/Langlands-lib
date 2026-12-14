import Langlands.Covering.KazhdanPatterson.KPScalarPowerRank
import Langlands.LocalField.IntegralMatrixReduction
import Langlands.KTheory.HilbertTameResidue
import Langlands.LocalField.RingHomContinuity

/-! # Irreducible reduction for tame scalar powers in the restricted rank range -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Matrix _root_.Polynomial ValuativeRel KTheory AffineGeneric IntegralMatrixReduction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n d r : ℕ} [NeZero n]

private theorem primitive_residue (hn : (n : 𝓀[F]) ≠ 0) (hζ : (primitiveRoots n F).Nonempty) :
    ∃ z : 𝓀[F], IsPrimitiveRoot z n := by
  obtain ⟨z, hz⟩ := hζ
  have h := (mem_primitiveRoots (NeZero.pos n)).mp hz
  let w : rootsOfUnity n F := ⟨(h.isUnit (NeZero.ne n)).unit, Units.ext h.pow_eq_one⟩
  have hw : IsPrimitiveRoot w n := IsPrimitiveRoot.coe_submonoidClass_iff.mp
    (h.isUnit_unit (NeZero.ne n))
  let e := rootsOfUnityResidueEquiv hn ⟨z, hz⟩
  exact ⟨((e w : (𝓀[F])ˣ) : 𝓀[F]), IsPrimitiveRoot.coe_units_iff.mpr
    (IsPrimitiveRoot.coe_submonoidClass_iff.mpr (hw.map_of_injective e.injective))⟩

private theorem pow_lift (hn : valuation F (n : F) = 1) {x : F} (hx : valuation F x = 1)
    {z : Residue F} (hz : z ^ n = resOf x) : ∃ y : F, y ^ n = x := by
  obtain ⟨b,hb,rfl⟩ := exists_resOf_eq z
  have hb' : resOf (b ^ n) = resOf x := by
    rw [← hz, resOf_of_le_one hb, ← map_pow]
    exact resOf_coe ((⟨b,hb⟩ : 𝒪[F]) ^ n)
  have hb1 : valuation F (b ^ n) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hb
  have hs : valuation F (b ^ n - x) < 1 := by
    apply (resOf_eq_zero_iff (((valuation F).map_sub _ _).trans (max_le hb1 hx.le))).mp
    rw [sub_eq_add_neg, resOf_add hb1 (by rw [Valuation.map_neg, hx]), resOf_neg hx.le, hb',
      add_neg_cancel]
  have h0 : x ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hx]; exact one_ne_zero)
  have ht : valuation F (b ^ n / x - 1) < 1 := by
    rw [div_sub_one h0, map_div₀, hx, div_one]
    exact hs
  obtain ⟨c,hc⟩ := LocalFieldRingHom.exists_pow_eq_of_valuation_sub_one_lt_one ht hn
  have hc0 : c ≠ 0 := by
    intro he
    rw [← hc, he, zero_pow (NeZero.ne n), zero_sub, Valuation.map_neg, map_one] at ht
    exact lt_irrefl _ ht
  exact ⟨b / c, by rw [div_pow, div_eq_iff (pow_ne_zero n hc0), mul_comm, hc, div_mul_cancel₀ _ h0]⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kp_reduce_pow {M : Matrix (Fin d) (Fin d) F} (hi : IsIntegralMatrix M) (k : ℕ) :
    reduce (M ^ k) = reduce M ^ k := by
  have h (a : ℕ) : IsIntegralMatrix (M ^ a) := by
    induction a with
    | zero => rw [pow_zero]; exact isIntegralMatrix_one
    | succ a ih => rw [pow_succ]; exact ih.mul hi
  induction k with
  | zero => rw [pow_zero, pow_zero, reduce_one]
  | succ a ih => rw [pow_succ, reduce_mul (h a) hi, ih, pow_succ]

/-- In the restricted rank range, tame irreducible scalar powers remain irreducible
modulo the maximal ideal if the matrix size is greater than one. -/
def KPResidualScalarPower (F : Type*) [Field F] [ValuativeRel F] (n r : ℕ) : Prop :=
  n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id) →
  valuation F (n : F) = 1 → (primitiveRoots n F).Nonempty →
  ∀ d : ℕ, 1 < d → d ≤ r → ∀ (M : Matrix (Fin d) (Fin d) F) (x : F),
    IsIntegralMatrix M → valuation F x = 1 → M ^ n = algebraMap F _ x →
    Irreducible M.charpoly → Irreducible (reduce M).charpoly

theorem kpResidualScalarPower : KPResidualScalarPower F n r := by
  intro hc hn hζ d hd hdr M x hi hx hM hir
  have hn' : (n : 𝓀[F]) ≠ 0 := by
    have hu : IsUnit (n : 𝒪[F]) := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation F))).2 (by simpa only [map_natCast] using hn)
    simpa only [map_natCast] using (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu
  obtain ⟨z, hz⟩ := primitive_residue hn' hζ
  have hx' : resOf x ≠ 0 := fun h => (resOf_eq_zero_iff hx.le).mp h |>.ne hx
  have hred : reduce M ^ n = algebraMap (Residue F) _ (resOf x) := by
    rw [← kp_reduce_pow hi, hM, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases h : i = j <;> simp [reduce, h]
  refine (kpScalarPowerRank hc hn' z hz d (by omega) hdr _ _ hx' hred ?_).1
  rintro ⟨w, hw⟩
  obtain ⟨a, ha⟩ := pow_lift hn hx hw
  have hzero : aeval M (X ^ n - C x) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hM, sub_self]
  have hdvd := hir.prime.dvd_of_dvd_pow
    (BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero M _ hzero)
  have hp := X_pow_sub_C_splits_of_isPrimitiveRoot
    ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec) ha
  have he := (hp.of_dvd (X_pow_sub_C_ne_zero (NeZero.pos n) _) hdvd).natDegree_eq_one_of_irreducible hir
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at he
  omega

end Langlands.KazhdanPatterson
