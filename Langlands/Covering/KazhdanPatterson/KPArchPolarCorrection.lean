import Langlands.Covering.KazhdanPatterson.KPArchPolarConjugation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
open Real Set
namespace Langlands.KazhdanPatterson.KPArchRadial
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- A commuting involution bringing a matrix into the positive determinant, positive trace region. -/
def CorrectsTrace (r g : G) : Prop :=
  r ^ 2 = 1 ∧ Commute r g ∧ 0 < (r * g).val.det ∧ 0 < realTrace (r * g)

theorem correctsTrace_one {g : G} (hd : 0 < g.val.det) (ht : 0 < realTrace g) :
    CorrectsTrace 1 g := by simp [CorrectsTrace, hd, ht]

theorem correctsTrace_neg_one {g : G} (hd : 0 < g.val.det) (ht : realTrace g < 0) :
    CorrectsTrace (-1) g := by
  refine ⟨by simp, by simp [Commute, SemiconjBy], ?_, ?_⟩
  · simpa [Matrix.det_neg] using hd
  rw [realTrace_eq] at ht ⊢
  have ht' : g.val.trace < 0 := neg_of_mul_neg_right ht (inv_pos.mpr (radius_pos g)).le
  rw [neg_one_mul, Units.val_neg, Matrix.trace_neg]
  exact mul_pos (inv_pos.mpr (radius_pos _)) (neg_pos.mpr ht')

namespace PolarSection
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* G}
  (σ : PolarSection p) (hp : IsCoveringMap p) (hc : p.ker ≤ Subgroup.center E)
  (h₂ : ∀ k : p.ker, k.val ^ 2 = 1)

include hp hc h₂ in
theorem lift_sq_corrected (b e : E) (hr : CorrectsTrace (p b) (p e)) :
    σ.lift (p e ^ 2) = b ^ 2 * e ^ 2 := by
  obtain ⟨hs, hm, hd, ht⟩ := hr
  let g := p b * p e
  have hg : g ∈ polarDomain := mem_polarDomain_of_trace hd (by linarith)
  have hk : b * e * (σ.lift g)⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, σ.proj _ hg]
    exact mul_inv_cancel g
  let k : p.ker := ⟨_, hk⟩
  have he : b * e = k.val * σ.lift g := (inv_mul_cancel_right (b * e) (σ.lift g)).symm
  have hbg : Commute b (σ.lift g) := by
    have hg' : p b * g * (p b)⁻¹ = g := by
      have h : Commute (p b) g := (Commute.refl _).mul_right hm
      rw [h.eq, mul_inv_cancel_right]
    have H := σ.lift_conj hd (by linarith) hp b
    rw [hg'] at H
    exact (eq_mul_inv_iff_mul_eq.mp H).symm
  have hbk : Commute b k.val := Subgroup.mem_center_iff.mp (hc k.property) b
  have hbe : Commute b e := by
    change b * e = e * b
    apply mul_left_cancel (a := b)
    rw [← mul_assoc b e b, he, hbk.mul_right hbg |>.eq]
  have hkg : Commute k.val (σ.lift g) := (Subgroup.mem_center_iff.mp (hc k.property) _).symm
  have hgs : g ^ 2 = p e ^ 2 := by rw [show g = _ from rfl, hm.mul_pow, hs, one_mul]
  rw [← hgs, σ.lift_sq hd hp ht, ← hbe.mul_pow, he, hkg.mul_pow, h₂, one_mul]

end PolarSection
/-- Trace-free part scaled to have eigenvalues ±1 when the determinant is negative. -/
def reflectionMatrix (g : G) : M :=
  (√(g.val.trace ^ 2 - 4 * g.val.det))⁻¹ • ((2 : ℝ) • g.val - g.val.trace • (1 : M))

theorem reflectionMatrix_det {g : G} (hd : g.val.det < 0) : (reflectionMatrix g).det = -1 := by
  have hp : 0 < g.val.trace ^ 2 - 4 * g.val.det := by nlinarith [sq_nonneg g.val.trace]
  have hh : ((2 : ℝ) • g.val - g.val.trace • (1 : M)).det = -(g.val.trace ^ 2 - 4 * g.val.det) := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  rw [reflectionMatrix, Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hp.le, hh,
    mul_neg, inv_mul_cancel₀ hp.ne']

/-- Involution distinguishing the two real eigenlines of a negative determinant matrix. -/
def reflection {g : G} (hd : g.val.det < 0) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (reflectionMatrix g)
    (by rw [reflectionMatrix_det hd]; norm_num)

theorem reflection_val {g : G} (hd : g.val.det < 0) : (reflection hd).val = reflectionMatrix g := rfl

theorem correctsTrace_reflection {g : G} (hd : g.val.det < 0) : CorrectsTrace (reflection hd) g := by
  let A := (2 : ℝ) • g.val - g.val.trace • (1 : M)
  have hp : 0 < g.val.trace ^ 2 - 4 * g.val.det := by nlinarith [sq_nonneg g.val.trace]
  have hA : A * A = (g.val.trace ^ 2 - 4 * g.val.det) • (1 : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have ht : (A * g.val).trace = g.val.trace ^ 2 - 4 * g.val.det := by
    simp [A, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Units.ext
    rw [sq, Units.val_mul, reflection_val, reflectionMatrix, Units.val_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, inv_pow, Real.sq_sqrt hp.le]
    rw [hA, inv_smul_smul₀ hp.ne']
  · change reflection hd * g = g * reflection hd
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, reflection_val, reflectionMatrix,
      smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · rw [Units.val_mul, Matrix.det_mul, reflection_val, reflectionMatrix_det hd, neg_one_mul]
    exact neg_pos.mpr hd
  · rw [realTrace_eq, Units.val_mul, reflection_val, reflectionMatrix, smul_mul_assoc,
      Matrix.trace_smul, ht]
    exact mul_pos (inv_pos.mpr (radius_pos _)) (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp)) hp)

theorem exists_correctsTrace {g : G} (ht : realTrace g ≠ 0) : ∃ r : G, CorrectsTrace r g := by
  rcases (Matrix.GeneralLinearGroup.det_ne_zero g).lt_or_gt with hd | hd
  · exact ⟨_, correctsTrace_reflection hd⟩
  rcases ht.lt_or_gt with h | h
  · exact ⟨_, correctsTrace_neg_one hd h⟩
  exact ⟨_, correctsTrace_one hd h⟩

theorem CorrectsTrace.sq_mem {r g : G} (hr : CorrectsTrace r g) : g ^ 2 ∈ polarDomain := by
  have h := sq_mem_polarDomain hr.2.2.1 hr.2.2.2.ne'
  rwa [hr.2.1.mul_pow, hr.1, one_mul] at h

end Langlands.KazhdanPatterson.KPArchRadial
