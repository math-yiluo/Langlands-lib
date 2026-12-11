import Langlands.Analysis.HolomorphicSystemSolutions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Coordinate evolution and its exponential-polynomial expansion -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

local instance : NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- Evolution at complex time `t` for the constant equation `g' = B g`. -/
def constantSystemEvolution (B : E →L[ℂ] E) (t : ℂ) : E →L[ℂ] E :=
  NormedSpace.exp (t • B)

/-- Displacing a solution of a constant system along one coordinate applies the
evolution for that coordinate to its initial value. -/
theorem eq_constantSystemEvolution_of_mem_holomorphicSystemSolutions [CompleteSpace E]
    [DecidableEq ι] {A : ι → E →L[ℂ] E} {F : (ι → ℂ) → E}
    (hF : F ∈ holomorphicSystemSolutions (fun i _ => A i) univ)
    (x : ι → ℂ) (i : ι) (t : ℂ) :
    F (x + Pi.single i t) = constantSystemEvolution (A i) t (F x) := by
  let g (s : ℂ) := F (x + Pi.single i s)
  have hg (s : ℂ) : HasDerivAt g (A i (g s)) s := by
    have hline : HasDerivAt (fun z : ℂ => x + Pi.single i z) (Pi.single i 1) s := by
      simpa only [← Pi.single_smul', smul_eq_mul, mul_one, one_smul] using
        (((hasDerivAt_id' s).smul_const (Pi.single i (1 : ℂ))).const_add x)
    have h := (hF _ (mem_univ _)).comp_hasDerivAt s hline
    change HasDerivAt g (systemDerivative (fun j _ => A j) _ _ (Pi.single i 1)) s at h
    convert h using 1
    rw [systemDerivative_apply, Finset.sum_eq_single i]
    · simp [g]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  have hzero (s : ℂ) :
      HasDerivAt (fun z : ℂ => NormedSpace.exp (z • -A i) (g z)) 0 s := by
    have h := (hasDerivAt_exp_smul_const (-A i) s).clm_apply (hg s)
    simpa only [mul_apply_eq_comp, neg_apply, map_neg, neg_add_cancel] using h
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hzero s).differentiableAt) (fun s => (hzero s).deriv) t 0
  change NormedSpace.exp (t • -A i) (g t) = NormedSpace.exp ((0 : ℂ) • -A i) (g 0) at hconst
  rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hconst
  have hinv : NormedSpace.exp (t • A i) * NormedSpace.exp (t • -A i) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (t • A i)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  change g t = NormedSpace.exp (t • A i) (F x)
  calc
    g t = (NormedSpace.exp (t • A i) * NormedSpace.exp (t • -A i)) (g t) := by
      rw [hinv, one_apply_eq_self]
    _ = NormedSpace.exp (t • A i) (F x) := by
      rw [mul_apply_eq_comp, hconst]
      simp [g]

private theorem constantSystemEvolution_apply_of_pow_sub_eq_zero [CompleteSpace E]
    (B : E →L[ℂ] E) (v : E) (μ t : ℂ) (d : ℕ)
    (hv : ((B - μ • 1) ^ d) v = 0) :
    constantSystemEvolution B t v =
      Complex.exp (μ * t) •
        ∑ n ∈ Finset.range d, t ^ n • (Nat.factorial n : ℂ)⁻¹ • ((B - μ • 1) ^ n) v := by
  let C := B - μ • 1
  have hscalar : algebraMap ℂ (E →L[ℂ] E) (μ * t) = t • (μ • (1 : E →L[ℂ] E)) := by
    ext w
    simp [smul_smul, mul_comm μ t]
  have hsplit : t • B = algebraMap ℂ (E →L[ℂ] E) (μ * t) + t • C := by
    rw [hscalar, ← smul_add]
    congr 1
    simp [C]
  rw [constantSystemEvolution, hsplit, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, mul_apply_eq_comp,
    ContinuousLinearMap.algebraMap_apply]
  congr 1
  let ev := ContinuousLinearMap.apply ℂ E v
  change ev (NormedSpace.exp (t • C)) =
    ∑ n ∈ Finset.range d, t ^ n • (Nat.factorial n : ℂ)⁻¹ • (C ^ n) v
  rw [NormedSpace.exp_eq_tsum ℂ, ev.map_tsum (NormedSpace.expSeries_summable' (t • C))]
  rw [tsum_eq_sum (s := Finset.range d)]
  · apply Finset.sum_congr rfl
    intro n _
    simp only [ev, ContinuousLinearMap.apply_apply, smul_pow, smul_apply, smul_smul]
    rw [mul_comm]
  · intro n hn
    have hdn : d ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn
    change (C ^ d) v = 0 at hv
    have hkill : (C ^ (d + k)) v = 0 := by
      rw [add_comm, pow_add, mul_apply_eq_comp, hv, map_zero]
    simp [ev, smul_pow, hkill]

/-- In finite dimension, the evolution of a fixed vector is a finite sum of
exponentials times vector-valued polynomials. -/
theorem exists_expPolynomial_constantSystemEvolution [CompleteSpace E] [FiniteDimensional ℂ E]
    (B : E →L[ℂ] E) (v : E) :
    ∃ (S : Finset ℂ) (d : ℂ → ℕ) (c : ℂ → ℕ → E), ∀ t,
      constantSystemEvolution B t v =
        ∑ μ ∈ S, ∑ n ∈ Finset.range (d μ), (Complex.exp (μ * t) * t ^ n) • c μ n := by
  classical
  let Bₗ : Module.End ℂ E := B.toLinearMap
  have hmem : v ∈ ⨆ μ, Bₗ.maxGenEigenspace μ := by
    rw [Bₗ.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  obtain ⟨parts, hparts, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
  choose d hd using fun μ => (Module.End.mem_maxGenEigenspace _ _ _).mp (hparts μ)
  let c (μ : ℂ) (n : ℕ) := (Nat.factorial n : ℂ)⁻¹ • ((B - μ • 1) ^ n) (parts μ)
  refine ⟨parts.support, d, c, fun t => ?_⟩
  change ∑ μ ∈ parts.support, parts μ = v at hsum
  rw [← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro μ _
  have hkill : ((B - μ • 1) ^ d μ) (parts μ) = 0 := by
    change (↑((B - μ • 1) ^ d μ) : Module.End ℂ E) (parts μ) = 0
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact hd μ
  rw [constantSystemEvolution_apply_of_pow_sub_eq_zero B (parts μ) μ t (d μ) hkill,
    Finset.smul_sum]
  simp only [c, mul_smul]

end Langlands.Analysis
