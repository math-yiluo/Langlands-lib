import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.CompactJacquetSingleSlope
import Langlands.LinearAlgebra.IntegralMatrixCharpoly
import Langlands.Representation.Hecke.TestFunction

open private hasUnitRoots_scalar_mul from Langlands.BaseChange.CompactJacquetSingleSlope

/-! # The single-slope cutoff on a determinant-order slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis ValuativeRel _root_.Polynomial

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "T" => LocalFieldData.ofInstances F

/-- A field unit has additive order zero exactly when its valuation is one. -/
theorem ord_eq_zero_iff_valuation_eq_one (z : Fˣ) :
    (T).ord (z : F) = 0 ↔ valuation F (z : F) = 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  change -WithZero.log (e (valuation F (z : F))) = 0 ↔ _
  rw [neg_eq_zero]
  constructor
  · intro h
    apply e.injective
    rw [map_one]
    have hz : e (valuation F (z : F)) ≠ 0 :=
      (map_ne_zero e).mpr ((valuation F).ne_zero_iff.mpr z.ne_zero)
    simpa [h] using (WithZero.exp_log hz).symm
  · intro h
    rw [h, map_one, WithZero.log_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem hasUnitRoots_charpoly_iff {n : ℕ} (g : GeneralLinear n F) :
    HasUnitRoots g.val.charpoly ↔
      IsIntegral (valuation F).integer g.val ∧ valuation F (determinant g : F) = 1 := by
  have hdet : valuation F (determinant g : F) = valuation F (g.val.charpoly.coeff 0) := by
    change valuation F g.val.det = _
    rw [Matrix.det_eq_sign_charpoly_coeff, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul]
  rw [hdet]
  refine and_congr_left' ⟨?_, ?_⟩
  · intro h
    have hlift : g.val.charpoly ∈ Polynomial.lifts (algebraMap (valuation F).integer F) :=
      (Polynomial.lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_, h i⟩, rfl⟩
    obtain ⟨P, hP, _, hmonic⟩ := lifts_and_natDegree_eq_and_monic hlift (Matrix.charpoly_monic _)
    refine ⟨P, hmonic, ?_⟩
    change aeval g.val P = 0
    rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq (valuation F).integer F _).symm, hP]
    exact Matrix.aeval_self_charpoly _
  · intro h i
    exact (Valuation.integer.integers (valuation F)).isIntegral_iff_v_le_one.mp
      (Langlands.LinearAlgebra.isIntegral_charpoly_coeff h i)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem hasUnitRoots_charpoly_pow_iff {n k : ℕ} (g : GeneralLinear n F) (hk : 0 < k) :
    HasUnitRoots (g ^ k).val.charpoly ↔ HasUnitRoots g.val.charpoly := by
  rw [hasUnitRoots_charpoly_iff, hasUnitRoots_charpoly_iff,
    map_pow determinant, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow (valuation F)]
  change (IsIntegral (valuation F).integer (g.val ^ k) ∧ valuation F (determinant g : F) ^ k = 1) ↔ _
  exact and_congr ⟨IsIntegral.of_pow hk, fun h => h.pow k⟩
    (pow_eq_one_iff_of_nonneg zero_le hk.ne')

/-- The set of matrices whose determinants have the specified normalized order. -/
def determinantOrderSlice (n : ℕ) (t : ℤ) : Set (GeneralLinear n F) :=
  {g | (T).ord (determinant g : F) = t}

theorem isClopen_determinantOrderSlice (n : ℕ) (t : ℤ) :
    IsClopen (determinantOrderSlice (F := F) n t) := by
  have hs : determinantOrderSlice (F := F) n t =
      (fun g => (determinantOrder F n g).toAdd) ⁻¹' ({t} : Set ℤ) := by
    ext g
    change (T).ord (determinant g : F) = t ↔
      (Plancherel.fieldOrderUnits F (determinant g)).toAdd = t
    rw [Plancherel.fieldOrderUnits_toAdd]
    rfl
  rw [hs]
  exact ⟨(isClosed_discrete _).preimage (continuous_determinantOrder_toAdd F n),
    (isOpen_discrete _).preimage (continuous_determinantOrder_toAdd F n)⟩

/-- Restriction of test functions to a fixed determinant-order slice. -/
abbrev determinantOrderCutoff (n : ℕ) (t : ℤ) :=
  SchwartzBruhat.cutoff (isClopen_determinantOrderSlice (F := F) n t)

theorem determinantOrderCutoff_mem_biInvariant {n : ℕ} (t : ℤ) {K L : Subgroup (GeneralLinear n F)}
    (hK : ∀ k : K, (T).ord (determinant (k : GeneralLinear n F) : F) = 0)
    (hL : ∀ l : L, (T).ord (determinant (l : GeneralLinear n F) : F) = 0)
    {f : SchwartzBruhat (GeneralLinear n F)} (hf : f ∈ Hecke.TestFunction.biInvariant K L) :
    determinantOrderCutoff n t f ∈ Hecke.TestFunction.biInvariant K L := by
  classical
  have hord_mul (g h : GeneralLinear n F) :
      (T).ord (determinant (g * h) : F) =
        (T).ord (determinant g : F) + (T).ord (determinant h : F) := by
    rw [map_mul, Units.val_mul, (T).ord_mul (determinant g).ne_zero (determinant h).ne_zero]
  constructor
  · intro k g
    have hmem : (k : GeneralLinear n F) * g ∈ determinantOrderSlice n t ↔
        g ∈ determinantOrderSlice n t := by
      change (T).ord (determinant ((k : GeneralLinear n F) * g) : F) = t ↔ _
      rw [hord_mul, hK, zero_add]
      rfl
    simp only [determinantOrderCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_apply, hmem, hf.1]
  · intro l g
    have hmem : g * (l : GeneralLinear n F) ∈ determinantOrderSlice n t ↔
        g ∈ determinantOrderSlice n t := by
      change (T).ord (determinant (g * (l : GeneralLinear n F)) : F) = t ↔ _
      rw [hord_mul, hL, add_zero]
      rfl
    simp only [determinantOrderCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_apply, hmem, hf.2]

private theorem mem_compactSlopeSet_iff_singleSlope_of_order {n b : ℕ}
    (hb : 0 < b) (c : Fˣ) (g : GeneralLinear (n + 1) F)
    (horder : (n + 1 : ℤ) * (T).ord (c : F) + (b : ℤ) * (T).ord (determinant g : F) = 0) :
    g ∈ compactSlopeSet (n + 1) c b ↔ g ∈ compactJacquetSingleSlopeSet (n + 1) := by
  let w := determinant g
  let z := c ^ (n + 1) * w ^ b
  have hz : valuation F (z : F) = 1 := by
    apply (ord_eq_zero_iff_valuation_eq_one z).mp
    change (T).ord (((c ^ (n + 1) * w ^ b : Fˣ)) : F) = 0
    rw [Units.val_mul, (T).ord_mul (Units.ne_zero _) (Units.ne_zero _)]
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      (T).ord_zpow, (T).ord_zpow]
    push_cast
    exact horder
  have hpow (x : Fˣ) (j k : ℕ) :
      (GeneralLinear.scalar x * g ^ j) ^ k = GeneralLinear.scalar (x ^ k) * g ^ (j * k) := by
    have hcomm : Commute (GeneralLinear.scalar x) (g ^ j) :=
      Matrix.GeneralLinearGroup.scalar_commute x (g ^ j)
    rw [hcomm.mul_pow, map_pow, ← pow_mul]
  have heq : (GeneralLinear.scalar c * g ^ b) ^ (n + 1) =
      GeneralLinear.scalar z * (GeneralLinear.scalar w⁻¹ * g ^ (n + 1)) ^ b := by
    rw [hpow, hpow, ← mul_assoc, ← map_mul, Nat.mul_comm b]
    have hcancel : z * w⁻¹ ^ b = c ^ (n + 1) := by simp [z, inv_pow, mul_assoc]
    rw [hcancel]
  rw [mem_compactJacquetSingleSlopeSet_iff (Nat.succ_pos n)]
  change HasUnitRoots (GeneralLinear.scalar c * g ^ b).val.charpoly ↔
    HasUnitRoots (GeneralLinear.scalar w⁻¹ * g ^ (n + 1)).val.charpoly
  rw [← hasUnitRoots_charpoly_pow_iff _ (Nat.succ_pos n), heq,
    hasUnitRoots_scalar_mul z hz, hasUnitRoots_charpoly_pow_iff _ hb]

/-- The prescribed slope cutoff is the single-slope cutoff on the
corresponding determinant-order slice. -/
def CompactSlopeDeterminantCutoffStatement : Prop :=
  ∀ (n : ℕ) (a t : ℤ) (b : ℕ) (_hb : 0 < b) (c : Fˣ),
    (T).ord (c : F) = -a → (b : ℤ) * t = a * (n + 1 : ℤ) →
    ∀ f : SchwartzBruhat (GeneralLinear (n + 1) F),
      compactSlopeCutoff (n + 1) c b f =
        SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen n) (determinantOrderCutoff (n + 1) t f)

theorem compactSlopeDeterminantCutoff : CompactSlopeDeterminantCutoffStatement (F := F) := by
  classical
  intro n a t b hb c hc ht f
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have hslice (g : GeneralLinear (n + 1) F) :
      g ∈ compactSlopeSet (n + 1) c b ↔
        g ∈ compactJacquetSingleSlopeSet (n + 1) ∧ g ∈ determinantOrderSlice (n + 1) t := by
    have hbalance (h : g ∈ determinantOrderSlice (n + 1) t) :
        (n + 1 : ℤ) * (T).ord (c : F) + (b : ℤ) * (T).ord (determinant g : F) = 0 := by
      change (T).ord (determinant g : F) = t at h
      rw [h, hc, ht]
      ring
    constructor
    · intro hg
      have h := determinantOrder_of_mem_compactSlopeSet hc hg
      have hdet : g ∈ determinantOrderSlice (n + 1) t := by
        apply mul_left_cancel₀ hb'
        exact h.trans ht.symm
      exact ⟨(mem_compactSlopeSet_iff_singleSlope_of_order hb c g (hbalance hdet)).mp hg, hdet⟩
    · rintro ⟨hs, hd⟩
      exact (mem_compactSlopeSet_iff_singleSlope_of_order hb c g (hbalance hd)).mpr hs
  ext g
  simp only [compactSlopeCutoff, determinantOrderCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_apply,
    hslice]
  by_cases hs : g ∈ compactJacquetSingleSlopeSet (n + 1) <;> simp [hs]

end Langlands.BaseChange
