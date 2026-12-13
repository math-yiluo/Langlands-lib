import Langlands.Covering.KazhdanPatterson.KPWhittakerShellFunction
import Langlands.Covering.KazhdanPatterson.KPRankOneComparison

/-! # Coroot lifts associated to the simple Gauss decomposition of GL₂ -/

noncomputable section

namespace Langlands.KazhdanPatterson.QuadraticGauss

open GeneralLinear (permutation)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F]
  {σ : CentralTwoCocycle (GeneralLinear (1 + 1) F) (rootsOfUnity 2 F)}
  (hn : ((2 : ℕ) : F) ≠ 0)
  {g : σ.Extension} (hg : projection σ g = permutation (1 + 1) F (simpleSwap (0 : Fin 1)))

local notation "T̃" => leviPreimage (singletons (1 + 1)) σ
local notation "γ" => kpSimpleGaussTorus hn (0 : Fin 1) hg

/-- The quotient of two diagonal Gauss factors lifting `diag(a,a⁻¹)`. -/
def lift (a : Fˣ) : T̃ := (γ 1)⁻¹ * γ a⁻¹

theorem units_lift (a : Fˣ) : torusUnits σ (lift hn hg a) = kpRootDiagonal 0 1 a := by
  rw [lift, map_mul, map_inv, torusUnits_kpSimpleGaussTorus, torusUnits_kpSimpleGaussTorus]
  funext j
  rw [kpRootDiagonal_apply (by decide : (0 : Fin (1+1)) ≠ 1)]
  fin_cases j <;> simp

variable (H : Fˣ →* Fˣ →* rootsOfUnity 2 F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity 2 F, a ^ 2 = 1)
  (hσ : ∀ t v : Fin (1 + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

include hσ hskew in
theorem commutator_lift (a : Fˣ) (b : T̃) :
    ⁅lift hn hg a, b⁆ = leviCoefficientInclusion σ (singletons (1 + 1))
      (H a (torusUnits σ b 1 / torusUnits σ b 0)) := by
  rw [commutatorElement_leviPreimage σ H c hσ, units_lift,
    torusCommutatorPairing_kpRootDiagonal c H hskew]

include hσ hskew hA in
theorem lift_mul (a b : Fˣ) :
    lift hn hg (a * b) = lift hn hg a *
      leviCoefficientInclusion σ (singletons (1 + 1)) (H a b)⁻¹ * lift hn hg b := by
  obtain ⟨x, hx⟩ := torusUnits_surjective σ (Pi.mulSingle (0 : Fin 1).castSucc a⁻¹)
  have hcomm : ⁅x, lift hn hg b⁆ =
      leviCoefficientInclusion σ (singletons (1 + 1)) (H a b)⁻¹ := by
    have he : H b a = H a b := (hskew a b).trans (inv_eq_of_mul_eq_one_right
      (by rw [← sq, hA]))
    rw [← commutatorElement_inv, commutator_lift hn hg H c hσ hskew, hx]
    simp [he]
  rw [← hcomm, commutatorElement_def]
  have ha : γ a⁻¹ = torusPermutationConj σ hg x * γ 1 * x⁻¹ := by
    simpa only [mul_one] using kpSimpleGaussTorus_mul_left hn hg hx (1 : Fˣ)
  unfold lift
  rw [mul_inv, kpSimpleGaussTorus_mul_left hn hg hx, ha]
  group

/-- If the ratio of the two coordinates is a square, the element is a central
translate of a coroot lift. -/
theorem central_mul_lift (b : T̃) (y : Fˣ)
    (hy : y ^ 2 = torusUnits σ b 1 / torusUnits σ b 0) :
    ∃ (z : Subgroup.center T̃) (a : Fˣ), b = z.val * lift hn hg a := by
  let a := torusUnits σ b 0
  refine ⟨⟨b * (lift hn hg a)⁻¹, ?_⟩, a, (inv_mul_cancel_right b _).symm⟩
  apply mem_center_of_torusUnits_eq_pow σ (s := ![1, y * a])
  rw [map_mul, map_inv, units_lift]
  funext i
  rw [Pi.pow_apply, Pi.mul_apply, Pi.inv_apply,
    kpRootDiagonal_apply (by decide : (0 : Fin (1 + 1)) ≠ 1)]
  fin_cases i
  · simp [a]
  · simp [mul_pow, hy, a, div_eq_mul_inv]
    group

end Langlands.KazhdanPatterson.QuadraticGauss
