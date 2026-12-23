import Langlands.Covering.KazhdanPatterson.KPTraceSpinDiagonal

/-! # The real signed square on the split torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory KPArchRadial
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (projection inl sectionMap sectionMap_mul)
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
local notation "H" => realQuadraticHilbertSymbol
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open scoped Classical
variable {m : ℕ}
local notation "S" => (kpSignRootOfUnity (F := ℝ) (by decide : Even 2))

/-- Product of minus signs for pairs of negative diagonal entries. -/
def kpTraceSplitSign (a : Fin m → ℝˣ) : ℤˣ :=
  ∏ p : KPIndexPair m, if (a p.val.1 : ℝ) < 0 ∧ (a p.val.2 : ℝ) < 0 then -1 else 1

theorem kpTraceRealRootSign_split (a : Fin m → ℝˣ) (ha : Function.Injective a) :
    kpTraceRealRootSign (fun i => ((a i : ℝ) : ℂ)) = kpTraceSplitSign a := by
  unfold kpTraceRealRootSign kpTraceSplitSign
  refine Finset.prod_congr rfl fun p _ => ?_
  have h : (a p.val.1 : ℝ) ≠ a p.val.2 := fun e => ne_of_lt p.property (ha (Units.ext e))
  simp [kpTraceRealPairSign, h]

theorem kpTraceSplitSign_pos {a : Fin m → ℝˣ} (ha : ∀ i, 0 < (a i : ℝ)) :
    kpTraceSplitSign a = 1 := by
  refine Finset.prod_eq_one fun p _ => ?_
  rw [ite_eq_right (fun h => (ha _).not_gt h.1)]

theorem kpTraceSplitSign_torusPairing (a : Fin m → ℝˣ) (c : ℤ) :
    torusPairing H c a a = S (kpTraceSplitSign a) * H (∏ i, a i) (∏ i, a i) ^ c := by
  rw [torusPairing_apply, Finset.prod_subtype (Finset.univ.filter
    fun p : Fin m × Fin m => p.1 < p.2) (p := fun p : Fin m × Fin m => p.1 < p.2)
    (fun p => by simp) (fun p => H (a p.1) (a p.2)), kpTraceSplitSign, map_prod S]
  apply congrArg (· * H (∏ i, a i) (∏ i, a i) ^ c)
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [realQuadraticHilbertSymbol_apply]
  split_ifs
  swap
  · exact (map_one S).symm
  apply Subtype.ext
  apply Units.ext
  change (-1 : ℝ) = ((↑(-1 : ℤˣ) : ℤ) : ℝ)
  simp

variable (c : ℤ)
local notation "τ" => (realSpinKPCocycle m c)
local notation "D" => (realSpinKPModel m c)

theorem realSignedSquare_diagonal (a : Fin m → ℝˣ) :
    realSignedSquare c (kpTraceSplitSign a) (diagonalUnits a) = realSpinDiagonalLift c (a ^ 2) := by
  have hp := pow_eq_kpNthPowerLift τ (n := 2) (fun b => Subtype.ext b.property)
    (realSpinDiagonalLift c a)
  rw [projection_realSpinDiagonalLift, sq, realSpinDiagonalLift_mul,
    kpTraceSplitSign_torusPairing] at hp
  rw [realSignedSquare, determinant_diagonalUnits, diagonalDeterminant_apply, ← hp,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc, ← mul_assoc (S _),
    ← sq, show (S (kpTraceSplitSign a)) ^ 2 = 1 from Subtype.ext (S _).property,
    one_mul, zpow_neg, inv_mul_cancel, map_one, one_mul, sq]

private theorem diagonalLift_eq_lift_double (a : Fin m → ℝˣ) (t : Fin m → ℝ)
    (ht : ∀ i, Real.exp (t i) = |(a i : ℝ)|) :
    realSpinDiagonalLift c (a ^ 2) = (D).lift ((2 : ℝ) • t,1) := by
  let r := fun i => Units.mk0 (Real.exp (t i)) (Real.exp_pos _).ne'
  have hr : r ^ 2 = a ^ 2 := by
    funext i
    apply Units.ext
    change Real.exp (t i) ^ 2 = (a i : ℝ) ^ 2
    rw [ht, sq_abs]
  have hd : H (∏ i, r i) (∏ i, r i) = 1 := by
    have hpos : 0 < ((∏ i, r i : ℝˣ) : ℝ) := by
      rw [Units.coe_prod]
      exact Finset.prod_pos fun i _ => Real.exp_pos _
    rw [realQuadraticHilbertSymbol_apply, ite_eq_right (fun h => hpos.not_gt h.1)]
  have hp := pow_eq_kpNthPowerLift τ (n := 2) (fun b => Subtype.ext b.property) ((D).lift (t,1))
  have he : projection τ ((D).lift (t,1)) = diagonalUnits r := by
    rw [← realSpinKPModel_proj, (D).proj_lift, Subgroup.coe_one, mul_one]
    exact Units.ext rfl
  have hp' := pow_eq_kpNthPowerLift τ (n := 2) (fun b => Subtype.ext b.property)
    (realSpinDiagonalLift c r)
  rw [he] at hp
  rw [projection_realSpinDiagonalLift, ← hp, sq, realSpinDiagonalLift_mul,
    kpTraceSplitSign_torusPairing, kpTraceSplitSign_pos (a := r) (fun _ => Real.exp_pos _), hd,
    map_one, one_zpow, mul_one, map_one, one_mul, ← sq, hr] at hp'
  rw [hp', sq, (D).lift_mul, two_smul]
  simp only [conjTorus_one, one_mul]

theorem realSignedSquare_split (a : Fin m → ℝˣ) (t : Fin m → ℝ)
    (ht : ∀ i, Real.exp (t i) = |(a i : ℝ)|) :
    realSignedSquare c (kpTraceSplitSign a) (diagonalUnits a) = (D).lift ((2 : ℝ) • t,1) :=
  (realSignedSquare_diagonal c a).trans (diagonalLift_eq_lift_double c a t ht)

end Langlands.KazhdanPatterson
