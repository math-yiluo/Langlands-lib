import Langlands.BaseChange.CompactSlopeDeterminantCutoff
import Langlands.BaseChange.CyclicRotationColumnTest

/-! # The slope of a repeated parahoric rotation test -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke ValuativeRel
open BushnellKutzko BushnellKutzko.SplitTypeJacquet RotationCosetTables
open CyclicRotationColumnTest CyclicSteinbergRectangularParameters

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "T" => LocalFieldData.ofInstances F

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem hasUnitRoots_scalar_mul_of_mem_J0 {m : ℕ} {blk : Fin (m + 1) → ℕ}
    {g : GeneralLinear (m + 1) F} (hg : g ∈ J0 F blk)
    {z : Fˣ} (hz : valuation F (z : F) = 1) :
    HasUnitRoots (GeneralLinear.scalar z * g).val.charpoly := by
  let M := (GeneralLinear.scalar z * g).val
  have hentry (i j : Fin (m + 1)) : valuation F (M i j) ≤ 1 := by
    change valuation F ((Matrix.scalar (Fin (m + 1)) (z : F) * g.val) i j) ≤ 1
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, map_mul, hz, one_mul]
    exact (hg.1 i j).1
  let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) (valuation F).integer :=
    fun i j => ⟨M i j, (Valuation.mem_integer_iff _ _).mpr (hentry i j)⟩
  have hM : M₀.map (valuation F).integer.subtype = M := rfl
  constructor
  · intro j
    change M.charpoly.coeff j ∈ (valuation F).integer
    rw [← hM, Matrix.charpoly_map, Polynomial.coeff_map]
    exact (M₀.charpoly.coeff j).property
  · have hdet : valuation F M.det = 1 := by
      change valuation F ((Matrix.GeneralLinearGroup.det (GeneralLinear.scalar z * g) : Fˣ) : F) = 1
      rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Units.val_mul,
        Units.val_pow_eq_pow_val, map_mul, map_pow, hz, one_pow, one_mul]
      exact IwahoriSliceTrace.valuation_det_of_mem_J0 hg
    rwa [Matrix.det_eq_sign_charpoly_coeff, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul] at hdet

/-- The repeated-shape test with rotation exponent `a*s` is bi-Iwahori-invariant
and is fixed by the slope `a/b` cutoff, where the ambient rank is `b*s`. -/
def CyclicRotationSlopeTestStatement : Prop :=
  ∀ {m s b : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
    (_hord : (T).ord (π : F) = 1) (α : BlockShape s)
    (hN : b * s = m + 1) (a : ℤ) (c : Fˣ) (_hc : (T).ord (c : F) = -a),
    let I := J0 F (blkOf (BlockShape.singletons (m + 1)))
    let f := rotationCosetTest hπ (repeatShape α b (m + 1) hN) (a * (s : ℤ))
    f ∈ TestFunction.biInvariant I I ∧ compactSlopeCutoff (m + 1) c b f = f

set_option maxHeartbeats 600000 in
theorem cyclicRotationSlopeTest : CyclicRotationSlopeTestStatement (F := F) := by
  classical
  intro m s b π hπ hord α hN a c hc I f
  let ϖ := Units.mk0 (π : F) (coe_uniformizer_ne_zero hπ)
  let H := J0 F (blkOf (repeatShape α b (m + 1) hN))
  let y := iwahoriRotation hπ m ^ (a * (s : ℤ))
  refine ⟨?_, ?_⟩
  · have h := (one_mul (m + 1)).symm
    have hle := iwahori_le_columnParahoric hπ h Nat.one_pos
    exact TestFunction.biInvariant_antitone hle hle
      (rotationCosetTest_mem_biInvariant_column hπ h Nat.one_pos α (fun i => one_dvd _) hN a)
  · apply SchwartzBruhat.cutoff_eq_self
    intro g hg
    have hgy : y⁻¹ * g ∈ H := by
      by_contra h
      apply hg
      exact (rotationCosetTest_apply hπ _ _ g).trans (ite_eq_right h)
    have hy : y ∈ Subgroup.normalizer (H : Set (GeneralLinear (m + 1) F)) := by
      have h := Subgroup.mem_normalizer_iff.mpr fun g =>
        (iwahoriRotation_pow_conj_mem_J0_repeatShape_iff hπ α b hN g).symm
      change iwahoriRotation hπ m ^ (a * (s : ℤ)) ∈ _
      rw [mul_comm, zpow_mul, zpow_natCast]
      exact zpow_mem h a
    have hpow (j : ℕ) : (y ^ j)⁻¹ * g ^ j ∈ H := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hprod : (y ^ (j + 1))⁻¹ * g ^ (j + 1) =
            (y⁻¹ * ((y ^ j)⁻¹ * g ^ j) * y) * (y⁻¹ * g) := by
          simp only [pow_succ, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
        rw [hprod]
        have h := (Subgroup.mem_normalizer_iff.mp (inv_mem hy) _).mp ih
        exact H.mul_mem (by simpa only [inv_inv] using h) hgy
    have hyb : y ^ b = GeneralLinear.scalar (ϖ ^ a) := by
      have hexp : a * (s : ℤ) * (b : ℤ) = ((m + 1 : ℕ) : ℤ) * a := by
        rw [← hN]
        push_cast
        ring
      dsimp only [y]
      rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, zpow_natCast,
        ParabolicConjugateParahoric.iwahoriRotation_pow_card_eq_scalar hπ m, map_zpow]
    have hval : valuation F ((c * ϖ ^ a : Fˣ) : F) = 1 := by
      apply (ord_eq_zero_iff_valuation_eq_one _).mp
      rw [Units.val_mul, (T).ord_mul c.ne_zero (Units.ne_zero _),
        Units.val_zpow_eq_zpow_val, (T).ord_zpow, show (T).ord (ϖ : F) = 1 from hord,
        hc, mul_one, neg_add_cancel]
    have heq : GeneralLinear.scalar c * g ^ b =
        GeneralLinear.scalar (c * ϖ ^ a) * ((y ^ b)⁻¹ * g ^ b) := by
      rw [map_mul, ← hyb, mul_assoc, mul_inv_cancel_left]
    change HasUnitRoots (GeneralLinear.scalar c * g ^ b).val.charpoly
    rw [heq]
    exact hasUnitRoots_scalar_mul_of_mem_J0 (hpow b) hval

end Langlands.BaseChange
