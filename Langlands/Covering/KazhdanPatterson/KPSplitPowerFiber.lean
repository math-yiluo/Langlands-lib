import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry
import Langlands.Covering.KazhdanPatterson.KPDiagonalStarSign

/-! # The power fibre over a regular diagonal matrix -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa KTheory

attribute [local instance] trivialCoefficientAction

section Fiber

variable {F : Type*} [Field F] {r n : ℕ}

private theorem diagonal_inj :
    Function.Injective (diagonalUnits : (Fin r → Fˣ) → GeneralLinear r F) := by
  intro a b h
  funext i
  apply Units.ext
  simpa only [diagonalUnits_val, Matrix.diagonal_apply_eq] using
    congrArg (fun x : GeneralLinear r F => x.val i i) h

/-- Multiplying the diagonal entries independently by roots of unity preserves their powers. -/
theorem kpSplitRoot_pow (d : Fin r → Fˣ) (z : Fin r → rootsOfUnity n F) :
    (fun i => (z i).val * d i) ^ n = d ^ n := by
  funext i
  change ((z i).val * d i) ^ n = d i ^ n
  rw [mul_pow, show (z i).val ^ n = 1 from (z i).property, one_mul]

/-- All roots of a regular diagonal power are obtained by independent root-of-unity twists. -/
def kpSplitPowerFiberEquiv (d : Fin r → Fˣ) (hd : Function.Injective (d ^ n)) :
    (Fin r → rootsOfUnity n F) ≃ {t : GeneralLinear r F // t ^ n = diagonalUnits d ^ n} :=
  Equiv.ofBijective (fun z => ⟨diagonalUnits (fun i => (z i).val * d i), by
    rw [← map_pow, kpSplitRoot_pow, map_pow]⟩) (by
    constructor
    · intro z w he
      have he' := diagonal_inj (congrArg Subtype.val he)
      funext i
      exact Subtype.ext (mul_right_cancel (congrFun he' i))
    · rintro ⟨t, ht⟩
      have hm : t ∈ glCentralizer (diagonalUnits (d ^ n)) := by
        rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff, map_pow, ← ht]
        exact Commute.self_pow t n
      rw [kp_glCentralizer_diagonalUnits _ hd] at hm
      obtain ⟨m, hm⟩ := hm
      let b (i : Fin r) := determinant (m i)
      have hmb : singletonLevi F b = m :=
        funext fun i => RankinSelberg.scalar_determinant_rankOne (m i)
      rw [← hmb, leviEmbedding_singletonLevi_eq_diagonalUnits] at hm
      have hb : b ^ n = d ^ n := diagonal_inj (by rw [map_pow, hm, ht, map_pow])
      let z (i : Fin r) : rootsOfUnity n F := ⟨b i / d i, by
        change (b i / d i) ^ n = 1
        rw [div_pow, show b i ^ n = d i ^ n from congrFun hb i, div_self']⟩
      refine ⟨z, Subtype.ext ?_⟩
      change diagonalUnits (fun i => b i / d i * d i) = t
      simpa only [div_mul_cancel] using hm)

/-- Reindex the double finite-support sum in the character identity. -/
theorem kpSplit_finsum_power_fiber (d : Fin r → Fˣ) (hd : Function.Injective (d ^ n))
    (f : GeneralLinear r F → ℂ) :
    (∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = diagonalUnits d ^ n), f t) =
      ∑ᶠ z : Fin r → rootsOfUnity n F, f (diagonalUnits (fun i => (z i).val * d i)) := by
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv (kpSplitPowerFiberEquiv d hd)]
  rfl

end Fiber

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]

/-- In a split regular fibre the star ratio in the character sum disappears. -/
theorem kpSplit_finsum_star (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin r → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (d : Fin r → Fˣ) (hd : Function.Injective (d ^ n)) (f : GeneralLinear r F → ℂ) :
    (∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = diagonalUnits d ^ n),
      f t * (ε.val (kpTwistedStarLiftRatio hn K H c (diagonalUnits d) t) : ℂ)) =
      ∑ᶠ z : Fin r → rootsOfUnity n F, f (diagonalUnits (fun i => (z i).val * d i)) := by
  rw [kpSplit_finsum_power_fiber d hd]
  apply finsum_congr
  intro z
  have hz : Function.Injective ((fun i => (z i).val * d i) ^ n) := by
    rw [kpSplitRoot_pow]; exact hd
  have hratio : kpTwistedStarLiftRatio hn K H c (diagonalUnits d)
      (diagonalUnits (fun i => (z i).val * d i)) = 1 := by
    rw [kpTwistedStarLiftRatio, kpTwistedStarMap_diagonalUnits hn hζ hA K H c hH hK d hd,
      kpTwistedStarMap_diagonalUnits hn hζ hA K H c hH hK _ hz, kpSplitRoot_pow, mul_inv_cancel]
    rfl
  rw [hratio, map_one, Units.val_one, mul_one]

end Langlands.KazhdanPatterson
