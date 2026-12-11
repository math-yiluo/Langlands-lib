import Langlands.Representation.Archimedean.LowestKTypeChart
import Langlands.Representation.Archimedean.LowestKTypeFrobenius
import Langlands.Representation.Archimedean.ComplexSwapJacquetProof
import Langlands.Representation.Archimedean.ComplexStandardSurjectionInjectiveReduction

/-!
# A rank-one swap intertwiner that does not vanish on a given vector

For `ds = pre ++ d :: e :: post` with `Re(t_d - t_e) ≥ 0`, let `F` be a `U(n)`-finite vector of
the standard module of `ds` whose values along the rank-one chart are
`F(s x(z)) = (1 + |z|²)^β`, `β = -1 - (t_d - t_e) - |l_e - l_d|/2`. The rank-one Jacquet
functional `Λ_c` of `ComplexSwapJacquetFunctional` (with `c = 1` if `l_d = l_e`, `c = i`
otherwise) does not vanish on `F`; the computation is that of the Library's
`ComplexSwapJacquet.exists_integral_integrand_ne_zero`, which uses only this profile. Frobenius
reciprocity then gives an intertwining map `S : X(ds) → X(pre ++ e :: d :: post)` with
`(S F)(1) = Λ_c(F) ≠ 0`.
-/

noncomputable section

open scoped Manifold ContDiff Matrix Matrix.Norms.Operator TensorProduct
open MeasureTheory

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.LowestKType

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean ComplexSwapJacquet
open ComplexPermutation ComplexLowestKType ComplexMinorProduct

variable {n : ℕ}

/-- **The rank-one Jacquet integral of a vector with the lowest profile.** -/
theorem exists_integral_ne_zero_of_profile (pre post : List ComplexCharacterData)
    (d e : ComplexCharacterData) (hn : (pre ++ d :: e :: post).length = n)
    (i j : Fin n) (hi : (i : ℕ) = pre.length) (hj : (j : ℕ) = i + 1)
    (hre : 0 ≤ (d.exponent - e.exponent).re) (F : Langlands.GeneralLinear n ℂ → ℂ)
    (hF : F ∈ kFiniteFunctions (complexStandardModule n (pre ++ d :: e :: post))
      (unitaryCompact ℂ n))
    (hφ : ∀ z, F (ComplexSwapJacquet.chart i j hj z) = Complex.exp ((-1 - (d.exponent - e.exponent) -
      ((((e.weight - d.weight).natAbs : ℝ) / 2 : ℝ) : ℂ)) * (Real.log (1 + ‖z‖ ^ 2) : ℂ))) :
    ∃ c : ℂ, ∫ z, integrand (pre ++ d :: e :: post) hn i j hj c F z ≠ 0 := by
  have hjval : (j : ℕ) = pre.length + 1 := by omega
  have hre' : 0 ≤ d.exponent.re - e.exponent.re := by simpa using hre
  set σ : ℂ := -1 - (d.exponent - e.exponent) -
      ((((e.weight - d.weight).natAbs : ℝ) / 2 : ℝ) : ℂ) with hσ
  have hφ' : (fun z => F (ComplexSwapJacquet.chart i j hj z)) =
      fun z => Complex.exp (σ * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) := funext hφ
  have hint_eq : ∀ c z : ℂ, integrand (pre ++ d :: e :: post) hn i j hj c F z =
      (kappa (pre ++ d :: e :: post) hn i c - kappa (pre ++ d :: e :: post) hn j c) *
          Complex.exp (σ * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) +
        ((2 * ‖z‖ ^ 2 * c.re / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * σ *
          Complex.exp (σ * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) := by
    intro c z
    rw [integrand, rightDerivative_chart_diag_j hn hj (Submodule.mem_inf.mp hF).1 c z, hφ',
      fderiv_exp_log_one_add_norm_sq_apply, hφ z]
    ring
  rcases eq_or_ne d.weight e.weight with hm | hm
  · -- equal weights: `c = 1`
    refine ⟨1, ?_⟩
    have hσ0 : σ = -1 - (d.exponent - e.exponent) := by
      rw [hσ, hm, sub_self]
      simp
    have hκ : kappa (pre ++ d :: e :: post) hn i 1 - kappa (pre ++ d :: e :: post) hn j 1 =
        2 * (d.exponent - e.exponent) + 2 := by
      rw [kappa_eq, kappa_eq, hi, hjval, posExponent_append_cons, posExponent_append_cons_succ]
      simp only [Complex.one_re, Complex.one_im]
      push_cast
      ring
    have hpt : ∀ z : ℂ, integrand (pre ++ d :: e :: post) hn i j hj 1 F z =
        (2 * (d.exponent - e.exponent) + 2) *
          Complex.exp ((σ - 1) * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) := by
      intro z
      have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
      have hE : Complex.exp (σ * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) =
          Complex.exp ((σ - 1) * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [show σ * (Real.log (1 + ‖z‖ ^ 2) : ℂ) =
            (σ - 1) * (Real.log (1 + ‖z‖ ^ 2) : ℂ) + (Real.log (1 + ‖z‖ ^ 2) : ℂ) by ring,
          Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos]
      have h1 : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [hint_eq, hκ, hE, hσ0, Complex.one_re]
      push_cast
      field_simp
      ring
    rw [show (fun z => integrand (pre ++ d :: e :: post) hn i j hj 1 F z) = _ from funext hpt,
      integral_const_mul, integral_one_add_norm_sq_cpow]
    · refine mul_ne_zero (ne_zero_of_re_pos ?_) (div_ne_zero ?_ (ne_zero_of_re_pos ?_))
      · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.sub_re, Complex.sub_im]
        norm_num
        linarith
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · rw [hσ0]
        simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.one_re]
        linarith
    · rw [hσ0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
  · -- different weights: `c = i`
    refine ⟨Complex.I, ?_⟩
    have hκ : kappa (pre ++ d :: e :: post) hn i Complex.I -
        kappa (pre ++ d :: e :: post) hn j Complex.I =
          Complex.I * ((d.weight : ℂ) - (e.weight : ℂ)) := by
      rw [kappa_eq, kappa_eq, hi, hjval, posWeight_append_cons, posWeight_append_cons_succ]
      simp only [Complex.I_re, Complex.I_im]
      push_cast
      ring
    have hpt : ∀ z : ℂ, integrand (pre ++ d :: e :: post) hn i j hj Complex.I F z =
        (Complex.I * ((d.weight : ℂ) - (e.weight : ℂ))) *
          Complex.exp (σ * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) := by
      intro z
      rw [hint_eq, hκ, Complex.I_re]
      simp
    have hnat : (1 : ℝ) ≤ ((e.weight - d.weight).natAbs : ℝ) := by
      have h0 : (e.weight - d.weight).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hm))
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hσre : σ.re < -1 := by
      rw [hσ]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re]
      linarith
    rw [show (fun z => integrand (pre ++ d :: e :: post) hn i j hj Complex.I F z) = _ from
      funext hpt, integral_const_mul, integral_one_add_norm_sq_cpow hσre]
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) (div_ne_zero ?_ (ne_zero_of_re_pos ?_))
    · rw [sub_ne_zero]
      exact_mod_cast hm
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith

/-- The explicit rank-one Jacquet functional `Λ_c`, with the exponents of the swapped list. -/
theorem exists_jacquet_of_integral (pre post : List ComplexCharacterData)
    (d e : ComplexCharacterData) (hn : (pre ++ d :: e :: post).length = n)
    (hes : (pre ++ e :: d :: post).length = n) (i j : Fin n) (hi : (i : ℕ) = pre.length)
    (hj : (j : ℕ) = i + 1) (hre : 0 ≤ (d.exponent - e.exponent).re)
    (F : KFs n (pre ++ d :: e :: post)) (c : ℂ)
    (hne : ∫ z, integrand (pre ++ d :: e :: post) hn i j hj c F z ≠ 0) :
    ∃ ℓ : KFs n (pre ++ d :: e :: post) →ₗ[ℂ] ℂ,
      IsComplexJacquetFunctional n (complexStandardLie n (pre ++ d :: e :: post)) ℓ
        (listExponent n (pre ++ e :: d :: post) hes) (listWeight n (pre ++ e :: d :: post) hes) ∧
      ℓ F ≠ 0 := by
  have hgi : ∀ (l : List ComplexCharacterData) (hl : l.length = n) (k : Fin n),
      l.get (Fin.cast hl.symm k) = l[(k : ℕ)]'(by rw [hl]; exact k.2) := fun _ _ _ => rfl
  have hds_i : (pre ++ d :: e :: post).get (Fin.cast hn.symm i) = d := by
    rw [hgi _ hn]; exact getElem_append_cons_cons_left _ _ _ _ _ hi _
  have hds_j : (pre ++ d :: e :: post).get (Fin.cast hn.symm j) = e := by
    rw [hgi _ hn]; exact getElem_append_cons_cons_right _ _ _ _ _ (by omega) _
  have hes_i : (pre ++ e :: d :: post).get (Fin.cast hes.symm i) = e := by
    rw [hgi _ hes]; exact getElem_append_cons_cons_left _ _ _ _ _ hi _
  have hes_j : (pre ++ e :: d :: post).get (Fin.cast hes.symm j) = d := by
    rw [hgi _ hes]; exact getElem_append_cons_cons_right _ _ _ _ _ (by omega) _
  have hother : ∀ k : Fin n, k ≠ i → k ≠ j →
      (pre ++ e :: d :: post).get (Fin.cast hes.symm k) =
        (pre ++ d :: e :: post).get (Fin.cast hn.symm k) := by
    intro k hki hkj
    rw [hgi _ hes, hgi _ hn]
    apply getElem_append_cons_cons_of_ne
    · intro h; exact hki (Fin.ext (by omega))
    · intro h; exact hkj (Fin.ext (by omega))
  refine ⟨functional (chartLieFacts _ hn i j hj) (chartDecay pre post d e i j hi hj hre) c,
    ?_, ?_⟩
  · apply isComplexJacquetFunctional_functional
    · intro k hki hkj
      rw [kappa_one, listExponent, hother k hki hkj]
    · rw [kappa_one, listExponent, hes_i, hds_j, hj]
      push_cast
      ring
    · rw [kappa_one, listExponent, hes_j, hds_i, hj]
      push_cast
      ring
    · intro k hki hkj
      rw [kappa_I, listWeight, hother k hki hkj]
    · rw [kappa_I, listWeight, hes_i, hds_j]
    · rw [kappa_I, listWeight, hes_j, hds_i]
  · rw [functional_apply]
    exact hne

/-- **A swap intertwiner that does not vanish on a vector with the lowest profile.** The lists
are given up to equality. -/
theorem exists_swap_ne_zero (ds es pre post : List ComplexCharacterData)
    (d e : ComplexCharacterData) (hds : ds = pre ++ d :: e :: post)
    (hes : es = pre ++ e :: d :: post) (hn : ds.length = n)
    (i j : Fin n) (hi : (i : ℕ) = pre.length) (hj : (j : ℕ) = i + 1)
    (hre : 0 ≤ (d.exponent - e.exponent).re) (f : KF n ds) (k₀ : Matrix.unitaryGroup (Fin n) ℂ)
    (C : ℂ) (hC : C ≠ 0)
    (hval : ∀ z, (f : Langlands.GeneralLinear n ℂ → ℂ)
      (ComplexSwapJacquet.chart i j hj z * Unitary.toUnits k₀) =
        C * Complex.exp ((-1 - (d.exponent - e.exponent) -
          ((((e.weight - d.weight).natAbs : ℝ) / 2 : ℝ) : ℂ)) * (Real.log (1 + ‖z‖ ^ 2) : ℂ))) :
    ∃ S : KF n ds →ₗ[ℂ] KF n es,
      IsComplexStandardIntertwining n (complexStandardRep n es) (complexStandardLie n es) ds S ∧
        S f ≠ 0 := by
  subst hds hes
  have hes' : (pre ++ e :: d :: post).length = n := (length_swap pre post d e).trans hn
  set F : KF n (pre ++ d :: e :: post) :=
    C⁻¹ • complexStandardRep n (pre ++ d :: e :: post) k₀ f with hFdef
  have hFval : ∀ z, (F : Langlands.GeneralLinear n ℂ → ℂ) (ComplexSwapJacquet.chart i j hj z) =
      Complex.exp ((-1 - (d.exponent - e.exponent) -
        ((((e.weight - d.weight).natAbs : ℝ) / 2 : ℝ) : ℂ)) * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) := by
    intro z
    rw [hFdef, Submodule.coe_smul, Pi.smul_apply, complexStandardRep_apply_apply, hval,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  obtain ⟨c, hc⟩ := exists_integral_ne_zero_of_profile pre post d e hn i j hi hj hre F F.2 hFval
  obtain ⟨ℓ, hJ, hℓF⟩ := exists_jacquet_of_integral pre post d e hn hes' i j hi hj hre F c hc
  have hℓ : ℓ ≠ 0 := fun h => hℓF (by rw [h, LinearMap.zero_apply])
  obtain ⟨S, hS, hSv⟩ := exists_intertwining_of_jacquet _ _ hes' ℓ hℓ hJ
  refine ⟨S, hS, fun h0 => hℓF ?_⟩
  rw [← hSv, hFdef, map_smul, hS.map_rep, h0, map_zero, smul_zero]
  rfl

/-! ## Lists of characters given by functions -/

theorem ofFn_eq_split (b : Fin n → ComplexCharacterData) (i j : Fin n) (hj : (j : ℕ) = i + 1) :
    List.ofFn b = (List.ofFn b).take i ++ b i :: b j :: (List.ofFn b).drop (i + 2) := by
  have hi : (i : ℕ) < (List.ofFn b).length := by simp
  have hj' : (i : ℕ) + 1 < (List.ofFn b).length := by simp; omega
  conv_lhs => rw [← List.take_append_drop i (List.ofFn b)]
  congr 1
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj']
  simp only [List.getElem_ofFn]
  congr 2
  · exact congrArg b (Fin.ext hj.symm)

theorem take_ofFn_comp_swap (b : Fin n → ComplexCharacterData) (i j : Fin n)
    (hj : (j : ℕ) = i + 1) :
    (List.ofFn (b ∘ Equiv.swap i j)).take i = (List.ofFn b).take i := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
  have hm : (m : ℕ) < i := by simp at h1; omega
  congr 1
  rw [Equiv.swap_apply_of_ne_of_ne]
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega

theorem drop_ofFn_comp_swap (b : Fin n → ComplexCharacterData) (i j : Fin n)
    (hj : (j : ℕ) = i + 1) :
    (List.ofFn (b ∘ Equiv.swap i j)).drop (i + 2) = (List.ofFn b).drop (i + 2) := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
  congr 1
  rw [Equiv.swap_apply_of_ne_of_ne]
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega

theorem ofFn_swap_eq_split (b : Fin n → ComplexCharacterData) (i j : Fin n)
    (hj : (j : ℕ) = i + 1) :
    List.ofFn (b ∘ Equiv.swap i j) =
      (List.ofFn b).take i ++ b j :: b i :: (List.ofFn b).drop (i + 2) := by
  rw [ofFn_eq_split (b ∘ Equiv.swap i j) i j hj, take_ofFn_comp_swap b i j hj,
    drop_ofFn_comp_swap b i j hj]
  simp

theorem chart_mul_swap (i j : Fin n) (hj : (j : ℕ) = i + 1) (z : ℂ) :
    ComplexSwapJacquet.chart i j hj z * Unitary.toUnits (permUnitary (Equiv.swap i j)) =
      (Matrix.GeneralLinearGroup.transvection j i (ne_of_val_eq_succ hj).symm z :
        Langlands.GeneralLinear n ℂ) := by
  apply Units.ext
  change Matrix.swap ℂ i j * Matrix.transvection i j z * Matrix.swap ℂ i j =
    Matrix.transvection j i z
  exact swap_mul_transvection_mul_swap z

theorem log_rho (z : ℂ) : Real.log (rho z) = Real.log (1 + ‖z‖ ^ 2) / 2 :=
  Real.log_sqrt (by positivity)

/-- **The swap of a lowest `U(n)`-type vector.** For characters `b` with
`Re(t_i - t_{i+1}) ≥ 0`, some intertwiner from the standard module of `b` to that of
`b ∘ (i i+1)` does not vanish on the lowest `U(n)`-type vector. -/
theorem exists_swap_lowest (b : Fin n → ComplexCharacterData) (i j : Fin n)
    (hj : (j : ℕ) = i + 1) (hre : 0 ≤ ((b i).exponent - (b j).exponent).re)
    (σ : Equiv.Perm (Fin n)) (c : Fin n → ℕ) (e : ℤ)
    (hw : ∀ k, (b (σ k)).weight = minorWeight c e k)
    (f : KF n (List.ofFn b)) (hf : IsLowestVector (List.ofFn b) σ c e f) :
    ∃ S : KF n (List.ofFn b) →ₗ[ℂ] KF n (List.ofFn (b ∘ Equiv.swap i j)),
      IsComplexStandardIntertwining n (complexStandardRep n (List.ofFn (b ∘ Equiv.swap i j)))
        (complexStandardLie n (List.ofFn (b ∘ Equiv.swap i j))) (List.ofFn b) S ∧ S f ≠ 0 := by
  have hilen : (i : ℕ) = ((List.ofFn b).take i).length := by
    simp only [List.length_take, List.length_ofFn]
    exact (min_eq_left i.isLt.le).symm
  refine exists_swap_ne_zero (List.ofFn b) (List.ofFn (b ∘ Equiv.swap i j))
    ((List.ofFn b).take i) ((List.ofFn b).drop (i + 2)) (b i) (b j) (ofFn_eq_split b i j hj)
    (ofFn_swap_eq_split b i j hj) (List.length_ofFn) i j hilen hj hre f
    (permUnitary (Equiv.swap i j) * (permUnitary σ.symm * revUnitary n))
    (minorMonomial c e (wZero n)) (minorMonomial_revUnitary_ne_zero c e) fun z => ?_
  rw [map_mul, ← mul_assoc, chart_mul_swap i j hj z,
    lowestVector_lower_value b σ c e hw f hf i j hj z, log_rho]
  congr 2
  have hjc : ((j : ℕ) : ℂ) = ((i : ℕ) : ℂ) + 1 := by rw [hj]; push_cast; ring
  rw [hjc]
  have habs : ((((b j).weight - (b i).weight).natAbs : ℤ) : ℂ) =
      (((((b j).weight - (b i).weight).natAbs : ℕ) : ℝ) : ℂ) := by
    rw [Int.cast_natCast, Complex.ofReal_natCast]
  rw [habs]
  push_cast
  ring

end Langlands.Archimedean.LowestKType
