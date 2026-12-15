import Langlands.BaseChange.AuxiliaryTransferUnit
import Langlands.BaseChange.ResidualTraceTest
import Langlands.Covering.KazhdanPatterson.KPResidualScalarPower
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition

/-! # Resultants of scalar multiples of topologically unipotent matrices -/

noncomputable section
namespace Langlands.KazhdanPatterson.EllipticStar

open _root_.Polynomial ValuativeRel AffineGeneric IntegralMatrixReduction
open BaseChange CharZeroLocalField Filter
open scoped _root_.Topology

variable {m : ℕ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

private theorem shifted_unipotent {k : Type} [Field k] (A : Matrix (Fin m) (Fin m) k)
    (h : IsNilpotent (A - 1)) (x : k) :
    (x • A).charpoly = (X - C x) ^ m := by
  have hn : IsNilpotent (x • A - Matrix.scalar _ x) := by
    have hs : Matrix.scalar (Fin m) x = x • (1 : Matrix (Fin m) (Fin m) k) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hs, ← smul_sub]
    exact h.smul x
  have he := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn))
  rw [Matrix.charpoly_sub_scalar, Fintype.card_fin] at he
  have hh := congrArg (fun P : k[X] => P.comp (X - C x)) he
  simpa only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, pow_comp] using hh

private theorem reduce_nil (z : GeneralLinear m F) (hz : IsIntegralMatrix z.val)
    (ht : Tendsto (fun k : ℕ => z ^ (residueChar F ^ k)) atTop (𝓝 1)) :
    IsNilpotent (reduce z.val - 1) := by
  cases isEmpty_or_nonempty (Fin m) with
  | inl h => exact ⟨1, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨e,he⟩ := (ht.eventually (ResidualTrace.eventually_entries_close 1)).exists
    have hu : reduce z.val ^ (residueChar F ^ e) = 1 := by
      rw [← kp_reduce_pow hz, reduce_eq_of_small_sub (N := 1) _ isIntegralMatrix_one, reduce_one]
      simpa only [IsSmallMatrix, Units.val_pow_eq_pow_val, Units.val_one, Matrix.sub_apply] using he
    let p := residueChar F
    have : Fact p.Prime := ⟨residueChar_prime F⟩
    let : CharP (Residue F) p := ringChar.charP _
    let M := Matrix (Fin m) (Fin m) (Residue F)
    let : CharP M p := charP_of_injective_algebraMap (algebraMap (Residue F) M).injective p
    refine ⟨p ^ e, ?_⟩
    rw [sub_pow_char_pow_of_commute p e (Commute.one_right _), hu, one_pow, sub_self]

private theorem reduced_charpoly (z : GeneralLinear m F) (hz : IsIntegralMatrix z.val)
    (ht : Tendsto (fun k : ℕ => z ^ (residueChar F ^ k)) atTop (𝓝 1)) (x : F)
    (hx : valuation F x ≤ 1) :
    (reduce (x • z.val)).charpoly = (X - C (resOf x)) ^ m := by
  have he : reduce (x • z.val) = resOf x • reduce z.val := by
    ext i j
    exact resOf_mul hx (hz i j)
  rw [he, shifted_unipotent _ (reduce_nil z hz ht)]

private theorem unit_resultant (A B : Matrix (Fin m) (Fin m) F)
    (hA : IsIntegralMatrix A) (hB : IsIntegralMatrix B)
    (hc : IsCoprime (reduce A).charpoly (reduce B).charpoly) :
    valuation F (A.charpoly.resultant B.charpoly) = 1 := by
  have ha := (toInteger A hA).charpoly_monic
  have hb := (toInteger B hB).charpoly_monic
  rw [charpoly_eq_map hA, charpoly_eq_map hB, ha.natDegree_map, hb.natDegree_map, resultant_map_map]
  apply AuxiliaryTransfer.valuation_eq_one_of_isUnit
  apply AuxiliaryTransfer.isUnit_of_residue_ne_zero
  rw [charpoly_reduce hA, charpoly_reduce hB] at hc
  rw [← resultant_map_map, ← ha.natDegree_map (IsLocalRing.residue 𝒪[F]),
    ← hb.natDegree_map (IsLocalRing.residue 𝒪[F])]
  exact resultant_ne_zero _ _ hc

/-- Distinct residual scalars separate two integral topologically unipotent blocks. -/
def UnipotentResultant (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) : Prop :=
  ∀ z w : GeneralLinear m F, IsIntegralMatrix z.val → IsIntegralMatrix w.val →
    Tendsto (fun k : ℕ => z ^ (residueChar F ^ k)) atTop (𝓝 1) →
    Tendsto (fun k : ℕ => w ^ (residueChar F ^ k)) atTop (𝓝 1) →
    ∀ x y : F, valuation F x ≤ 1 → valuation F y ≤ 1 → resOf x ≠ resOf y →
      valuation F ((x • z.val).charpoly.resultant (y • w.val).charpoly) = 1

theorem unipotentResultant : UnipotentResultant F m := by
  intro z w hz hw ht hu x y hx hy hxy
  apply unit_resultant (x • z.val) (y • w.val) (fun i j => val_mul_le_one hx (hz i j))
    (fun i j => val_mul_le_one hy (hw i j))
  rw [reduced_charpoly z hz ht x hx, reduced_charpoly w hw hu y hy]
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit).pow

end Langlands.KazhdanPatterson.EllipticStar
