import Langlands.BaseChange.RankOneNormNeighborhood
import Langlands.BaseChange.UnramifiedInductionHecke
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Group.GL.UnramifiedCharacter

/-! # Unit eigenvectors for the cyclic induction transfer factor -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

/-- The eigenvalue used in the Henniart–Herb transfer factor has an eigenvector
of normalized absolute value one in every rank of an unramified cyclic extension. -/
def CyclicInductionEigenunitStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier],
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    ∀ (d m : ℕ) (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier), IsCyclicAlgebra σ d →
      ∃ e : E.Carrier, LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1 ∧
        σ e = (-1) ^ (m * (d - 1)) * e

theorem cyclicInductionEigenunit : CyclicInductionEigenunitStatement.{u, v} := by
  intro p _ F E _ _ _ he d m σ hσ
  let TF := F.canonicalTopologicalData
  let TE := E.canonicalTopologicalData
  let a := m * (d - 1)
  let ε : F.Carrier := (-1) ^ a
  let s : E.Carrier := (-1) ^ a
  have hε : ε ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hs : s * s = 1 := by
    change (-1 : E.Carrier) ^ a * (-1) ^ a = 1
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  let x : E.Carrierˣ := Units.mk0 (algebraMap F.Carrier E.Carrier ε) ((map_ne_zero _).mpr hε)
  have hx : (x : E.Carrier) = s := by
    change algebraMap F.Carrier E.Carrier ((-1 : F.Carrier) ^ a) = _
    rw [map_pow, map_neg, map_one]
  have hNorm : Units.map (Algebra.norm F.Carrier) x = 1 := by
    apply Units.ext
    change Algebra.norm F.Carrier (algebraMap F.Carrier E.Carrier ε) = 1
    rw [Algebra.norm_algebraMap, hσ.2.1]
    change ((-1 : F.Carrier) ^ (m * (d - 1))) ^ d = 1
    rw [← pow_mul, mul_assoc, mul_comm (d - 1) d]
    exact ((Nat.even_mul_pred_self d).mul_left m).neg_one_pow
  obtain ⟨y, hy⟩ := hσ.exists_unit_div_sigma_eq_of_norm_eq_one x hNorm
  have hy' := congrArg (fun u : E.Carrierˣ => (u : E.Carrier)) hy
  rw [Units.val_div_eq_div_val, Units.coe_map] at hy'
  change (y : E.Carrier) / σ (y : E.Carrier) = (x : E.Carrier) at hy'
  have hyMul : (y : E.Carrier) = s * σ (y : E.Carrier) :=
    (div_eq_iff ((map_ne_zero σ).mpr y.ne_zero)).mp (hx ▸ hy')
  have hyEig : σ (y : E.Carrier) = s * (y : E.Carrier) := by
    calc
      σ (y : E.Carrier) = (s * s) * σ (y : E.Carrier) := by rw [hs, one_mul]
      _ = s * (y : E.Carrier) := by rw [mul_assoc, ← hyMul]
  let t := algebraMap F.Carrier E.Carrier TF.uniformizer
  have hπ : TF.uniformizer ≠ 0 := by
    intro h
    have ho := TF.ord_uniformizer
    rw [h, TF.ord_zero] at ho
    exact zero_ne_one ho
  have ht : t ≠ 0 := (map_ne_zero _).mpr hπ
  have htOrd : TE.ord t = 1 := by
    have h := LocalClassField.ramificationIndex_mul_ord_relative_algebraMap F E TF TE TF.uniformizer
    rw [← he, TF.ord_uniformizer] at h
    apply mul_left_cancel₀ (show (TF.ramificationIndex : ℤ) ≠ 0 by
      exact_mod_cast TF.ramificationIndex_pos.ne')
    exact h
  let n := TE.ord (y : E.Carrier)
  let e := t ^ (-n) * (y : E.Carrier)
  have he0 : e ≠ 0 := mul_ne_zero (zpow_ne_zero _ ht) y.ne_zero
  have heOrd : TE.ord e = 0 := by
    rw [show e = t ^ (-n) * (y : E.Carrier) from rfl, TE.ord_mul (zpow_ne_zero _ ht) y.ne_zero,
      TE.ord_zpow, htOrd, mul_one]
    exact neg_add_cancel n
  refine ⟨e, ?_, ?_⟩
  · rw [TE.residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact (TE.ord_eq_zero_iff_normalizedAbs (Units.mk0 e he0)).mp heOrd
  · change σ (t ^ (-n) * (y : E.Carrier)) = s * (t ^ (-n) * (y : E.Carrier))
    rw [map_mul, map_zpow₀, show σ t = t from σ.commutes _, hyEig]
    exact mul_left_comm _ _ _

end Langlands.BaseChange
