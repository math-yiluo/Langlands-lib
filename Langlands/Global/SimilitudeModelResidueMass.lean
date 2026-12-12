import Langlands.Global.SimilitudeLocalCongruenceIndex
import Langlands.Global.SpecialUnitaryResidueVolume
import Langlands.GroupScheme.IntegralModel.CongruenceIndex

/-! # Congruence indices and the mass of integral points -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

universe u v

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [HenselianLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)

local notation "k" => IsLocalRing.ResidueField R

/-- The residue-point mass of an integral model in dimension `d`. -/
def normalizedResiduePointCount (d : ℕ) : ℝ≥0 :=
  Langlands.Global.normalizedFiniteGroupOrder (rationalPoints M.specialFibre) (Nat.card k) d

variable [IsAffineHom G.X.hom] {H : Type v} [Group H] [MeasurableSpace H] [MeasurableMul H]

/-- If the level `n + 1` has mass `q⁻ᵈ⁽ⁿ⁺¹⁾`, the full integral subgroup has
mass `#G(k) / qᵈ`. Both subgroups can be viewed in an ambient measured group
via an injective homomorphism of generic points. -/
theorem measure_integralPoints_of_measure_congruenceSubgroupAt
    (hM : M.IsSmooth) (hprincipal : (IsLocalRing.maximalIdeal R).IsPrincipal)
    (hne : IsLocalRing.maximalIdeal R ≠ ⊥) {d : ℕ} (b : Module.Basis (Fin d) R M.LieModule)
    [Finite k] [Finite (rationalPoints M.specialFibre)] (n : ℕ)
    (f : rationalPoints G →* H) (hf : Function.Injective f)
    {J U : Subgroup H} (hJ : (M.congruenceSubgroupAt n.succPNat).map f = J)
    (hU : M.integralPoints.map f = U)
    (hj : MeasurableSet (J : Set H)) (hu : MeasurableSet (U : Set H))
    (m : Measure H) [m.IsMulLeftInvariant]
    (hm : m (J : Set H) = (((Nat.card k : ℝ≥0∞) ^ d)⁻¹) ^ (n + 1)) :
    m (U : Set H) = M.normalizedResiduePointCount d := by
  have hindex : J.relIndex U =
      (Nat.card k ^ d) ^ n * Nat.card (rationalPoints M.specialFibre) := by
    rw [← hJ, ← hU, Subgroup.relIndex_map_map_of_injective _ _ hf]
    exact M.relIndex_congruenceSubgroupAt_integralPoints hM hprincipal hne b n
  have hle : J ≤ U := by
    rw [← hJ, ← hU]
    exact Subgroup.map_mono (M.congruenceSubgroupAt_le_integralPoints n.succPNat)
  have hq : (Nat.card k : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := k)).ne'
  let : J.IsFiniteRelIndex U := Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr (by
    rw [hindex]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Nat.card_pos (α := k)).ne'))
      (Nat.card_pos (α := rationalPoints M.specialFibre)).ne')
  let Q : ℝ≥0 := (Nat.card k : ℝ≥0) ^ d
  have hQ : Q ≠ 0 := pow_ne_zero _ hq
  have hcancel : Q ^ n * (Q⁻¹) ^ (n + 1) = Q⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hQ, one_pow, one_mul]
  calc
    m (U : Set H) = (J.relIndex U : ℝ≥0∞) * m (J : Set H) :=
      (Shimura.AlgebraInvolution.relIndex_mul_measure_of_le J U hle hj hu m).symm
    _ = ↑((Nat.card (rationalPoints M.specialFibre) : ℝ≥0) *
        (Q ^ n * (Q⁻¹) ^ (n + 1))) := by
      rw [hindex, hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv hQ]
      simp only [Q, ENNReal.coe_pow, ENNReal.coe_natCast]
      ac_rfl
    _ = M.normalizedResiduePointCount d := by
      rw [hcancel]
      rfl

end Langlands.GroupScheme.IntegralModel
