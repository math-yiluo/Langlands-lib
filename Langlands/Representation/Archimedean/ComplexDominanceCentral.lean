import Langlands.Representation.Archimedean.StandardQuotientFactorization
import Langlands.Representation.Archimedean.ComplexPermutationKType

/-! # The real total of the exponents of a complex standard constituent -/

noncomputable section

open scoped Matrix TensorProduct Matrix.Norms.Operator

namespace Langlands.Archimedean.ComplexDominance

open Langlands.LocalFactor.Archimedean ComplexPermutation ComplexSwapJacquet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

private theorem standardLie_identity {ds : List ComplexCharacterData} (hn : ds.length = n)
    (f : KF n ds) :
    complexStandardLie n ds (1 ⊗ₜ[ℝ] (1 : Matrix (Fin n) (Fin n) ℂ)) f =
      (∑ j : Fin n, kappa ds hn j 1) • f := by
  apply Subtype.ext
  funext g
  rw [principalSeriesLie_one_tmul_apply_coe]
  change (rightDerivative (matrixModel ℂ n) (1 : Matrix (Fin n) (Fin n) ℂ)
      (f : Langlands.GeneralLinear n ℂ → ℂ)) g = (∑ j : Fin n, kappa ds hn j 1) * f.val g
  have hf := (mem_of_mem_kFs f.2 : f.val ∈ complexStandardModule n ds)
  have hdiag : (∑ j : Fin n, Matrix.single j j (1 : ℂ)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    · simp [Matrix.single_apply, h]
  have hg : (g : Matrix (Fin n) (Fin n) ℂ) =
      ∑ j : Fin n, Matrix.single j j (1 : ℂ) * (g : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Finset.sum_mul, hdiag, Matrix.one_mul]
  rw [rightDerivative_eq_fderiv hf.1, Matrix.mul_one]
  calc
    _ = ∑ j : Fin n, fderiv ℝ (unitsExtension f.val) (g : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.single j j (1 : ℂ) * (g : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [← map_sum, ← hg]
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => fderiv_unitsExtension_single_mul hn hf j 1 g

private theorem sum_exponents_eq_sum_get {ds : List ComplexCharacterData} (hn : ds.length = n) :
    (ds.map fun d => d.exponent.re).sum =
      ∑ j : Fin n, (ds.get (Fin.cast hn.symm j)).exponent.re := by
  subst n
  rw [← List.sum_ofFn]
  calc
    (ds.map fun d => d.exponent.re).sum =
        ((List.ofFn ds.get).map fun d => d.exponent.re).sum := by rw [List.ofFn_get]
    _ = _ := by
      rw [List.map_ofFn]
      rfl

/-- The real totals agree for two standard modules reaching the same nonzero quotient. -/
theorem sum_exponents_eq {ds es : List ComplexCharacterData}
    (hds : ds.length = n) (hes : es.length = n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {W : Submodule ℂ (KF n ds)}
    (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : KF n es →ₗ[ℂ] V} (hp : IsComplexStandardIntertwining n ρ π es p) (hp0 : p ≠ 0) :
    (es.map fun d => d.exponent.re).sum = (ds.map fun d => d.exponent.re).sum := by
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ 0 := by
    by_contra! h
    exact hp0 (LinearMap.ext h)
  obtain ⟨w, hw⟩ := hq.1 (p x)
  let Z := (1 : ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin n) (Fin n) ℂ)
  obtain ⟨hx', hpx⟩ := hp.2 1 x
  have he : π Z (p x) = (∑ j : Fin n, kappa es hes j 1) • p x := by
    rw [← hpx, ← map_smul]
    apply congrArg p
    refine (Subtype.ext ?_).trans (standardLie_identity hes x)
    exact (principalSeriesLie_one_tmul_apply_coe ℂ n (complexPositionCharacter es) 1 x).symm
  have hd : π Z (p x) = (∑ j : Fin n, kappa ds hds j 1) • p x := by
    rw [← hw, ← hq.2.2, ← map_smul]
    exact congrArg q (Subtype.ext (standardLie_identity hds (w : KF n ds)))
  have hc : (∑ j : Fin n, kappa es hes j 1) = ∑ j : Fin n, kappa ds hds j 1 := by
    apply sub_eq_zero.mp
    refine (smul_eq_zero.mp (show (_ : ℂ) • p x = 0 from ?_)).resolve_right hx
    rw [sub_smul, ← he, ← hd, sub_self]
  have hr := congrArg Complex.re hc
  have hre : (2 : ℂ).re = 2 := by norm_num
  have him : (2 : ℂ).im = 0 := by norm_num
  simp only [Complex.re_sum, kappa, Complex.one_re, Complex.ofReal_one, one_mul,
    Complex.one_im, Complex.ofReal_zero, zero_mul, add_zero, Complex.sub_re, Complex.add_re,
    Complex.mul_re, hre, him, sub_zero, Complex.natCast_re] at hr
  rw [sum_exponents_eq_sum_get hes, sum_exponents_eq_sum_get hds]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hr
  linarith

end Langlands.Archimedean.ComplexDominance
