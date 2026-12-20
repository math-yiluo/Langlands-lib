import Langlands.Endoscopy.Weighted.LocalExponential.CoordinateGraph
import Langlands.Endoscopy.Weighted.LocalExponential.Residue
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Eigenvalue limits for topologically nilpotent and unipotent matrices -/

noncomputable section

open Filter Topology Matrix

namespace Langlands.Endoscopy.Weighted.LocalExp

variable {n : ℕ}

theorem root_iff_mulVec {E : Type*} [Field E] {A : Matrix (Fin n) (Fin n) E} {z : E} :
    A.charpoly.IsRoot z ↔ ∃ v : Fin n → E, A *ᵥ v = z • v ∧ v ≠ 0 := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.apply_eq_smul, hv.2⟩
  · rintro ⟨v, hv, hv0⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩)

variable {K : Type*} [NontriviallyNormedField K] {E : Type*} [NormedField E]
  [NormedAlgebra K E]

theorem root_add_one {A : Matrix (Fin n) (Fin n) K} {z : E}
    (hz : ((A - 1).charpoly.map (algebraMap K E)).IsRoot z) :
    (A.map (algebraMap K E)).charpoly.IsRoot (z + 1) := by
  rw [← Matrix.charpoly_map] at hz
  change (((algebraMap K E).mapMatrix (A - 1))).charpoly.IsRoot z at hz
  rw [map_sub, map_one, root_iff_mulVec] at hz
  obtain ⟨v, hv, hv0⟩ := hz
  rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at hv
  exact root_iff_mulVec.mpr ⟨v, by rw [add_smul, one_smul]; exact hv, hv0⟩

private theorem tendsto_root_pow {A B : Matrix (Fin n) (Fin n) K} {z b : E} {s : ℕ → ℕ}
    (h : Tendsto (fun m => A ^ s m) atTop (𝓝 B))
    (hB : ∀ v : Fin n → E, (B.map (algebraMap K E)) *ᵥ v = b • v)
    (hz : (A.map (algebraMap K E)).charpoly.IsRoot z) :
    Tendsto (fun m => z ^ s m) atTop (𝓝 b) := by
  let f := algebraMap K E
  obtain ⟨v, hv, hv0⟩ := root_iff_mulVec.mp hz
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
  have hpow (k : ℕ) : ((A ^ k).map f) *ᵥ v = z ^ k • v := by
    rw [Matrix.map_pow]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]
  have hm : Tendsto (fun m => (((A ^ s m).map f) *ᵥ v) i) atTop
      (𝓝 (((B.map f) *ᵥ v) i)) := by
    simp only [mulVec, dotProduct, Matrix.map_apply]
    exact tendsto_finsetSum _ fun j _ =>
      (((continuous_algebraMap K E).tendsto _).comp (tendsto_entries.mp h i j)).mul_const _
  simp only [hpow, f, hB, Pi.smul_apply, smul_eq_mul] at hm
  simpa only [mul_div_cancel_right₀ _ hi] using hm.div_const (v i)

theorem norm_root_lt_one {A : Matrix (Fin n) (Fin n) K} {z : E}
    (h : Tendsto (fun m : ℕ => A ^ m) atTop (𝓝 0))
    (hz : (A.charpoly.map (algebraMap K E)).IsRoot z) : ‖z‖ < 1 := by
  rw [← Matrix.charpoly_map] at hz
  refine tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    (tendsto_root_pow (s := id) h (fun v => ?_) hz)
  change (algebraMap K E).mapMatrix (0 : Matrix (Fin n) (Fin n) K) *ᵥ v = _
  simp

theorem norm_root_sub_one_lt_one [IsUltrametricDist E] {p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) K} {z : E} (hp : ‖(p : E)‖ < 1)
    (h : Tendsto (fun m : ℕ => A ^ (p ^ m)) atTop (𝓝 1))
    (hz : (A.map (algebraMap K E)).charpoly.IsRoot z) : ‖z - 1‖ < 1 := by
  have h1 := tendsto_root_pow (s := fun m => p ^ m) (b := 1) h (fun v => by
    change (algebraMap K E).mapMatrix (1 : Matrix (Fin n) (Fin n) K) *ᵥ v = _
    simp) hz
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp h1 1 zero_lt_one).exists
  exact norm_sub_one_of_pow hp m (by rwa [← dist_eq_norm])

end Langlands.Endoscopy.Weighted.LocalExp
