import Langlands.Group.GL.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Algebra.Field.GeomSum

/-! # Separation of characteristic roots by limits of powers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Filter _root_.Matrix
open scoped _root_.Topology

variable {E : Type*} [NormedField E] {q : ℕ → ℕ} {m : ℕ}

/-- Convergence of powers to a scalar matrix forces convergence of the corresponding
powers of each eigenvalue after a continuous field embedding. -/
theorem tendsto_root_powers_of_scalar_limit {L : Type*} [Field L] [TopologicalSpace L]
    [IsTopologicalRing L] (σ : L →+* E) (hσ : Continuous σ) {r : ℕ}
    {B : GeneralLinear r L} {x : Lˣ} (h : Tendsto (fun j => B ^ q j) atTop (𝓝 (scalar x)))
    {a : E} (ha : (B.val.charpoly.map σ).IsRoot a) :
    Tendsto (fun j => a ^ q j) atTop (𝓝 (σ x)) := by
  let φ := Matrix.GeneralLinearGroup.map (n := Fin r) σ
  have hev : Module.End.HasEigenvalue (φ B).val.toLin' a := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_isRoot_charpoly]
    rwa [← Matrix.charpoly_map] at ha
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h0
    exact hv.2 (funext h0)
  have he (k : ℕ) : (φ (B ^ k)).val *ᵥ v = a ^ k • v := by
    rw [map_pow, Units.val_pow_eq_pow_val]
    change Matrix.toLinAlgEquiv' ((φ B).val ^ k) v = _
    rw [map_pow]
    exact hv.pow_apply k
  have hx : (φ (scalar x)).val *ᵥ v = σ x • v := by
    unfold φ
    rw [Matrix.GeneralLinearGroup.map_scalar]
    change (algebraMap E (Matrix (Fin r) (Fin r) E) (σ x)) *ᵥ v = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hc : Continuous (fun z : GeneralLinear r L => ((φ z).val *ᵥ v) i / v i) :=
    ((continuous_apply i).comp ((Units.continuous_val.comp hσ.generalLinearGroup_map).matrix_mulVec
      continuous_const)).div_const _
  simpa only [Function.comp_def, he, hx, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
    using (hc.tendsto (scalar x)).comp h

variable [IsUltrametricDist E]

private theorem torsion_limit_distance {z w : E} (hq : ∀ j, 0 < q j)
    (hm : 0 < m) (hmE : ‖(m : E)‖ = 1) (hw : w ^ m = 1) (hne : w ≠ 1)
    (h : Tendsto (fun j => z ^ q j) atTop (𝓝 w)) : ‖1 - z‖ = 1 := by
  let v := NormedField.valuation (K := E)
  have hwv : v w = 1 := (pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ v w) hm.ne').mp
    (by rw [← map_pow, hw, map_one])
  have hd : v (1 - w) = 1 := by
    refine le_antisymm (v.map_sub_le (map_one v).le hwv.le) (le_of_not_gt fun hlt => ?_)
    let a : v.valuationSubring := ⟨w, hwv.le⟩
    let ρ := IsLocalRing.residue v.valuationSubring
    have ha : ρ a = 1 := by
      rw [eq_comm, ← sub_eq_zero, ← map_one ρ, ← map_sub,
        IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
      exact hlt
    have hb : ∑ i ∈ Finset.range m, a ^ i = 0 := by
      apply Subtype.ext
      change ((∑ i ∈ Finset.range m, a ^ i : v.valuationSubring) : E) = 0
      simpa [a] using (show ∑ i ∈ Finset.range m, w ^ i = 0 by
        rw [geom_sum_eq hne, hw, sub_self, zero_div])
    have he : ρ (m : v.valuationSubring) = 0 := by
      simpa [ha] using congrArg ρ hb
    rw [IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff] at he
    exact (ne_of_lt (show ‖(m : E)‖ < 1 from he)) hmE
  have ht : Tendsto (fun j => ‖w - z ^ q j‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := w)).sub h).norm
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists
  have hjv : v (w - z ^ q j) < 1 := hj
  have hz : v z = 1 := by
    apply (pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ v z) (hq j).ne').mp
    rw [← map_pow]
    have he := v.map_sub_eq_of_lt_left (x := w) (y := w - z ^ q j) (hjv.trans_eq hwv.symm)
    rwa [sub_sub_cancel, hwv] at he
  have hle (k : ℕ) : v (1 - z ^ k) ≤ v (1 - z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, show 1 - z ^ k * z = (1 - z ^ k) + z ^ k * (1 - z) by ring]
      exact v.map_add_le ih (by rw [map_mul, map_pow, hz, one_pow, one_mul])
  have he := v.map_sub_eq_of_lt_left (x := 1 - w) (y := -(w - z ^ q j))
    (by rw [v.map_neg, hd]; exact hjv)
  rw [sub_neg_eq_add, sub_add_sub_cancel, hd] at he
  exact congrArg NNReal.toReal (le_antisymm (v.map_sub_le (map_one v).le hz.le)
    (he.ge.trans (hle (q j))))

/-- Powers converging to two different torsion units of order invertible in the residue
field give a trivial cross term in the absolute Weyl product. -/
def KPTorsionRootSeparation (E : Type*) [NormedField E] [IsUltrametricDist E] : Prop :=
  ∀ (q : ℕ → ℕ) (m : ℕ) (a b x y : E), (∀ j, 0 < q j) → 0 < m → ‖(m : E)‖ = 1 →
    x ^ m = 1 → y ^ m = 1 → x ≠ y → Tendsto (fun j => a ^ q j) atTop (𝓝 x) →
    Tendsto (fun j => b ^ q j) atTop (𝓝 y) → ‖1 - a / b‖ = 1

theorem kpTorsionRootSeparation : KPTorsionRootSeparation E := by
  intro q m a b x y hq hm hmE hx hy hne ha hb
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hy
    exact zero_ne_one hy
  apply torsion_limit_distance (w := x / y) hq hm hmE
  · rw [div_pow, hx, hy, div_one]
  · exact mt (div_eq_one_iff_eq hy0).mp hne
  · simp only [div_pow]; exact ha.div hb hy0

end Langlands.KazhdanPatterson
