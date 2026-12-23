import Langlands.Covering.KazhdanPatterson.KPTraceRealSignedSquare
import Langlands.Covering.KazhdanPatterson.RealSpinBruhat
import Langlands.Covering.KazhdanPatterson.KPArchPolarSign

/-! # Squares of real diagonal lifts and the principal section in rank two -/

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
variable {m : ℕ} (c : ℤ)

/-- The real spin lift of a diagonal matrix in normalized Bruhat coordinates. -/
def realSpinDiagonalLift (t : Fin m → ℝˣ) : (realSpinKPCocycle m c).Extension :=
  realSpinBruhatEquiv m c (sectionMap (realSpinBruhatKPCocycle m c) (diagonalUnits t))

theorem projection_realSpinDiagonalLift (t : Fin m → ℝˣ) :
    projection (realSpinKPCocycle m c) (realSpinDiagonalLift c t) = diagonalUnits t := by
  change (realSpinDiagonalLift c t).right = _
  rw [realSpinDiagonalLift, realSpinBruhatEquiv_right]
  rfl

theorem realSpinDiagonalLift_mul (s t : Fin m → ℝˣ) :
    realSpinDiagonalLift c s * realSpinDiagonalLift c t =
      inl (realSpinKPCocycle m c) (torusPairing H c s t) * realSpinDiagonalLift c (s*t) := by
  rw [realSpinDiagonalLift, realSpinDiagonalLift, ← map_mul, sectionMap_mul,
    realSpinBruhatKPCocycle_diagonal, ← map_mul, map_mul, realSpinBruhatEquiv_inl]
  rfl

theorem realSpinDiagonalLift_sq (t : Fin m → ℝˣ) (ht : ∀ i, t i * t i = 1) :
    realSpinDiagonalLift c t ^ 2 = inl (realSpinKPCocycle m c) (torusPairing H c t t) := by
  rw [pow_two, realSpinDiagonalLift_mul, show t*t = 1 from funext ht, realSpinDiagonalLift,
    map_one, show sectionMap (realSpinBruhatKPCocycle m c) 1 = 1 from rfl, map_one, mul_one]

local notation "τ" => (realSpinKPCocycle 2 c)
local notation "E" => (NormalizedTwoCocycle.Extension τ)
local notation "p" => (projection τ)
local notation "GL" => (Langlands.GeneralLinear 2 ℝ)
local notation "z₀" => (realSpinDiagonalLift c ![-1,-1])
local notation "d₀" => (realSpinDiagonalLift c ![-1,1])

private theorem realSpinDiagonalLift_sq_two (t : Fin 2 → ℝˣ) (ht : ∀ i, t i * t i = 1) :
    realSpinDiagonalLift c t ^ 2 =
      inl τ (H (t 0) (t 1) * H (t 0 * t 1) (t 0 * t 1) ^ c) := by
  have h : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun ij => ij.1 < ij.2) = {(0,1)} := by
    decide
  rw [realSpinDiagonalLift_sq c t ht, torusPairing_apply, h, Finset.prod_singleton, Fin.prod_univ_two]

private theorem realSpinDiagonalLift_neg : z₀ ^ 2 = inl τ (H (-1) (-1)) := by
  rw [realSpinDiagonalLift_sq_two c _ (by intro i; fin_cases i <;> simp)]
  simp

private theorem realSpinDiagonalLift_flip : d₀ ^ 2 = inl τ (H (-1) (-1) ^ c) := by
  rw [realSpinDiagonalLift_sq_two c _ (by intro i; fin_cases i <;> simp)]
  simp

private theorem realSpin_polarSign (x : GL) :
    polarSign z₀ d₀ x =
      inl τ (H (determinant x) (determinant x) ^ (-c)) *
      inl τ (kpSignRootOfUnity (by decide : Even 2)
        (if 0 < x.val.det ∧ x.val.trace < 0 then -1 else 1)) := by
  have hn : H (-1) (-1) = kpSignRootOfUnity (by decide : Even 2) (-1) := by
    rw [realQuadraticHilbertSymbol_apply]
    simp
    apply Subtype.ext
    apply Units.ext
    change (-1 : ℝ) = ((↑(-1 : ℤˣ) : ℤ) : ℝ)
    simp
  have he : H (determinant x) (determinant x) =
      if x.val.det < 0 then H (-1) (-1) else 1 := by
    simp [realQuadraticHilbertSymbol_apply, show (determinant x : ℝ) = x.val.det from rfl]
  rw [polarSign, realSpinDiagonalLift_neg, realSpinDiagonalLift_flip, he]
  rcases (Matrix.GeneralLinearGroup.det_ne_zero x).lt_or_gt with h | h
  · simp [h, h.not_gt, zpow_neg, rootsOfUnity_two_inv]
  · by_cases ht : x.val.trace < 0 <;> simp [h, h.not_gt, ht, hn]

theorem realSpin_principal_square (σ : PolarSection p) (x : GL) (ht : x.val.trace ≠ 0) :
    σ.lift (x ^ 2) =
      realSignedSquare c (if 0 < x.val.det ∧ x.val.trace < 0 then -1 else 1) x := by
  have hz : p z₀ = -1 := by
    rw [projection_realSpinDiagonalLift]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalUnits_val]
  have hd : p d₀ = axisFlip := by
    rw [projection_realSpinDiagonalLift]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalUnits_val, axisFlip_val]
  have h₂ : ∀ k : (p).ker, k.val ^ 2 = 1 :=
    fun k => (τ).ker_projection_pow 2 (fun a => Subtype.ext a.property) k.val k.property
  let e := sectionMap τ x
  have he : p e = x := rfl
  have h := σ.lift_square_sign (realSpinKP_isCoveringMap 2 c)
    (NormalizedTwoCocycle.Extension.projection_surjective τ)
    (τ).ker_projection_le_center h₂ z₀ d₀ hz hd e (by rwa [he])
  rw [pow_eq_kpNthPowerLift τ (n := 2) (fun a => Subtype.ext a.property) e, he,
    realSpin_polarSign, mul_assoc] at h
  exact h

end Langlands.KazhdanPatterson
