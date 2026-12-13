import Langlands.Covering.KazhdanPatterson.KPSphericalRootTorus

/-! # The two integral cells of the averaged simple-root integrand -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.PositiveSpherical GeneralLinear.IntegralReduction
  GeneralLinear.Iwasawa Conductor Multiplicative IsLocalRing

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  {i j : Fin (m+1)} (h : i.val + 1 = j.val)

local notation "v" => ValuativeRel.valuation F
local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "P" => MonoidHom.ker (reduction (Valuation.integer (ValuativeRel.valuation F)) m)
local notation "s" => simpleReflection i j
local notation "S" => integralPerm v (simpleReflection i j)

/-- The integral upper transvection at a parameter of nonnegative order. -/
def upperIntegral {x : F} (hx : 0 ≤ FML.ord F x) : K :=
  ⟨_, transvectionUnit_mem_maximalCompact i j (ne_of_succ h)
    ((FML.ord_nonneg_iff_mem_integer F x).mp hx)⟩

lemma upperIntegral_mem_ker {x : F} (hx : 0 < FML.ord F x) : upperIntegral h hx.le ∈ P := by
  rw [MonoidHom.mem_ker]
  apply Units.ext
  ext a b
  rw [reduction_apply]
  let y : O := ⟨x, (FML.ord_nonneg_iff_mem_integer F x).mp hx.le⟩
  have he : (integralEquiv O m).symm (upperIntegral h hx.le) a b = Matrix.transvection i j y a b := by
    apply Subtype.ext
    rw [integralEquiv_symm_apply_val]
    change Matrix.transvection i j x a b = _
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp [y]
  have hy : residue O y = 0 := by
    rw [residue_eq_zero_iff]
    exact (FML.mem_maximalIdeal_iff_ord_pos F y).mpr hx
  rw [he]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Units.val_one]
  split_ifs <;> simp only [map_add, map_one, map_zero, hy, add_zero]

lemma nU_simpleUpper_eq {x : F} (hx : 0 ≤ FML.ord F x) :
    M.nU (simpleUpper h x) = M.κ (upperIntegral h hx) := M.nU_eq_κ _ _ rfl

lemma rootLower_eq {x : F} (hx : 0 ≤ FML.ord F x) :
    M.rootLower h x = M.κ (S⁻¹ * upperIntegral h hx * S) := by
  rw [rootLower, M.nU_simpleUpper_eq h hx, map_mul, map_mul, map_inv]

lemma rootTorus_eq_integral {x : Fˣ} (hx : FML.ord F (x : F) = 0) :
    ∃ hd : diagonalUnits (kpRankOneDiagonal i j x) ∈ K, M.rootTorus h x = M.κ ⟨_, hd⟩ := by
  have hy : 0 ≤ FML.ord F ((x : F)⁻¹) := by rw [AddValuation.map_inv, hx, neg_zero]
  obtain ⟨k, hk⟩ : M.rootTorus h x ∈ M.κ.range := by
    rw [rootTorus, M.nU_simpleUpper_eq h hx.ge, M.nU_simpleUpper_eq h hy, M.rootLower_eq h hy]
    exact mul_mem (mul_mem (inv_mem ⟨_, rfl⟩) (mul_mem (inv_mem ⟨_, rfl⟩) ⟨_, rfl⟩)) (inv_mem ⟨_, rfl⟩)
  have he := M.proj_rootTorus h x
  rw [← hk, M.proj_κ] at he
  refine ⟨he ▸ k.property, ?_⟩
  rw [← hk]
  exact congrArg M.κ (Subtype.ext he)

variable (b : SphericalDominantExponents m) (U : Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m)) [U.FiniteIndex] [U.Normal]
  (hU : U ≤ M.cartanStabilizer b) (w : Equiv.Perm (Fin (m+1))) (hw : w⁻¹ i < w⁻¹ j)
  (z : Multiplicative (Fin (m+1) → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)

local notation "W" => integralPerm v w

include hU hz in
lemma rootAverage_pos {x : F} (hx : 0 < FML.ord F x) :
    M.rootAverage b U h z W x = M.permAverage b U z (s * w) := by
  have he : S⁻¹ * W = integralPerm v (s * w) := by
    rw [integralPerm_swap_inv]
    exact Subtype.ext (map_mul (permutation _ F) s w).symm
  rw [rootAverage, M.nU_simpleUpper_eq h hx.le,
    M.translatedAverage_κ_of_ker b U z hz hU _ _ _ (upperIntegral_mem_ker h hx),
    ← map_inv, ← one_mul (M.κ _), M.translatedAverage_κ b U z hz hU, he,
    M.translatedAverage_one, permAverage]

include hw in
lemma rootLower_stabilizer {x : F} (hx : 0 ≤ FML.ord F x) :
    W⁻¹ * (S⁻¹ * upperIntegral h hx * S) * W ∈ M.cartanStabilizer b := by
  apply M.lower_mem_cartanStabilizer
  have he : (S⁻¹ * upperIntegral h hx * S).val =
      PositiveSpherical.transvectionUnit j i (ne_of_succ h).symm x :=
    permutation_inv_conj_transvectionUnit_simple h x
  intro a c hac
  change ((permutation (m+1) F w)⁻¹ * (S⁻¹ * upperIntegral h hx * S).val * permutation (m+1) F w) a c = 0
  rw [he, permutation_inv_conj_entry, transvectionUnit_val, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne (w.injective.ne hac.ne), zero_add, Matrix.single_apply_of_ne]
  rintro ⟨hja, hic⟩
  simp [hja, hic] at hw
  exact (not_lt.mpr hac.le) hw

include hU hw hz

lemma rootAverage_nonpos {x : F} (hx : FML.ord F x ≤ 0) :
    M.rootAverage b U h z W x = M.translatedAverage b U z W (M.rootTorus h x) := by
  have hy : 0 ≤ FML.ord F x⁻¹ := by
    rw [AddValuation.map_inv]
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hx (show (0 : WithTop ℤ) < ⊤ by exact WithTop.coe_lt_top (0 : ℤ))))
    rw [← he, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx
    rw [← he]
    change ((0 : ℤ) : WithTop ℤ) ≤ ((-e : ℤ) : WithTop ℤ)
    rw [WithTop.coe_le_coe]
    exact neg_nonneg.mpr hx
  rw [rootAverage, M.root_factorization h, M.rootLower_eq h hy,
    M.translatedAverage_κ_of_stabilizer b U z hz hU _ _ _ (M.rootLower_stabilizer h b w hw hy),
    M.translatedAverage_nU b U z hz]

lemma rootAverage_unit {x : F} (hx : FML.ord F x = 0) :
    M.rootAverage b U h z W x = M.permAverage b U z w := by
  have hx' : x ≠ 0 := (FML.ord_ne_top_iff F).mp (by rw [hx]; exact WithTop.zero_ne_top)
  obtain ⟨hd, he⟩ := M.rootTorus_eq_integral h (x := Units.mk0 x hx') hx
  rw [Units.val_mk0] at he
  rw [M.rootAverage_nonpos h b U hU w hw z hz hx.le]
  rw [he, ← mul_one (M.κ _), M.translatedAverage_diag b U z hz, M.translatedAverage_one, permAverage]

end Langlands.KazhdanPatterson.CoverSphericalModel
