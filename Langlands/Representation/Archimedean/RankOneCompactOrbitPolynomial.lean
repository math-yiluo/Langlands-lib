import Langlands.Analysis.CompactPeakMoments
import Langlands.Representation.Archimedean.RankOneCompactPolynomialJets
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial

/-! # Finite translates on a unitary row orbit -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.RankOneQuadric

open MeasureTheory MvPolynomial
open scoped ComplexConjugate Matrix

variable {n : ℕ}

local notation "J" => Fin n
local notation "K" => Matrix.unitaryGroup J ℂ
local notation "P" => MvPolynomial (J ⊕ J) ℂ

/-- The algebra of unitary group functions polynomial in the chosen row
and its conjugate. -/
def compactOrbitPolynomialFunctions (o : J) : Subalgebra ℂ (K → ℂ) :=
  (aeval (fun i (u : K) => compactOrbitCoordinates o u i) : P →ₐ[ℂ] (K → ℂ)).range

private theorem aeval_compactOrbit_apply (o : J) (t : K → K) (p : P) (x : K) :
    (aeval (fun i u => compactOrbitCoordinates o (t u) i) p : K → ℂ) x =
      aeval (compactOrbitCoordinates o (t x)) p := by
  let e : (K → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ (fun _ : K => ℂ) x
  change (e.comp (aeval _)) p = _
  rw [show e.comp (aeval (fun i u => compactOrbitCoordinates o (t u) i)) =
      aeval (compactOrbitCoordinates o (t x)) by
    apply algHom_ext
    intro i
    simp [e]]

open UnitaryFinitePolynomial in
private def peakHeight (o : J) : C(K, ℝ) :=
  ⟨fun k => (1 + ((k : Matrix J J ℂ) o o).re) / 2,
    (continuous_const.add (Complex.continuous_re.comp
      (continuous_subtype_val.matrix_elem o o))).div_const 2⟩

private theorem peakHeight_mem_Icc (o : J) (k : K) :
    peakHeight o k ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary k.2 o o))
  change 0 ≤ (1 + ((k : Matrix J J ℂ) o o).re) / 2 ∧
    (1 + ((k : Matrix J J ℂ) o o).re) / 2 ≤ 1
  constructor <;> linarith [h.1, h.2]

/-- A unitary matrix fixes the chosen row when its chosen diagonal entry
has real part one. -/
private theorem row_eq_of_peakHeight (o : J) (k : K) (hk : peakHeight o k = 1) :
    ∀ j, (k : Matrix J J ℂ) o j = Pi.single (M := fun _ : J => ℂ) o 1 j := by
  let A : Matrix J J ℂ := k
  change (1 + (A o o).re) / 2 = 1 at hk
  have hre : (A o o).re = 1 := by linarith
  have hn := entry_norm_bound_of_unitary k.2 o o
  change ‖A o o‖ ≤ 1 at hn
  have him : (A o o).im = 0 := by
    have hs : ‖A o o‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 hn
    rw [Complex.sq_norm, Complex.normSq_apply, hre] at hs
    nlinarith [sq_nonneg (A o o).im]
  have hoo : A o o = 1 := Complex.ext (by simpa using hre) (by simpa using him)
  have hnorm : ∑ j : J, ‖A o j‖ ^ 2 = 1 := by
    have hu := congrArg (fun M : Matrix J J ℂ => M o o) (Unitary.mul_star_self_of_mem k.2)
    change (A * Aᴴ) o o = (1 : Matrix J J ℂ) o o at hu
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
      Complex.mul_conj', Matrix.one_apply_eq, ← Complex.ofReal_pow, ← Complex.ofReal_sum] at hu
    exact_mod_cast hu
  have hrest : ∑ j ∈ (Finset.univ.erase o), ‖A o j‖ ^ 2 = 0 := by
    have he := Finset.sum_erase_add (s := Finset.univ) (fun j => ‖A o j‖ ^ 2)
      (Finset.mem_univ o)
    rw [hnorm, hoo, norm_one, one_pow] at he
    linarith
  intro j
  by_cases hj : j = o
  · subst j
    simpa [A] using hoo
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖A o i‖)).mp
      hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hz' : A o j = 0 := by simpa using hz
    simpa [Pi.single_apply, hj, A] using hz'

private def peakKernel (o : J) : MvPolynomial (J ⊕ J) C(K, ℂ) :=
  C (ContinuousMap.const K (1 / 2 : ℂ)) +
    (C (ContinuousMap.const K (1 / 4 : ℂ)) * ∑ j : J,
    (X (Sum.inr j) * C (UnitaryFinitePolynomial.coord n (Sum.inl (j, o))) +
      X (Sum.inl j) * C (UnitaryFinitePolynomial.coord n (Sum.inr (j, o)))))

private theorem eval₂_peakKernel (o : J) (u k : K) :
    (peakKernel o).eval₂ (ContinuousMap.evalAlgHom ℂ ℂ k).toRingHom
      (compactOrbitCoordinates o u) = (peakHeight o (u * k) : ℂ) := by
  have hz : ((u * k : K) : Matrix J J ℂ) o o =
      ∑ j : J, (u : Matrix J J ℂ) o j * (k : Matrix J J ℂ) j o := by
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
  have hconj := congrArg (conj : ℂ → ℂ) hz
  simp only [map_sum, map_mul] at hconj
  change _ = (↑((1 + (((u * k : K) : Matrix J J ℂ) o o).re) / 2) : ℂ)
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hreal := RCLike.add_conj (((u * k : K) : Matrix J J ℂ) o o)
  change _ + conj _ = 2 * (↑((((u * k : K) : Matrix J J ℂ) o o).re) : ℂ) at hreal
  have hre : (↑((((u * k : K) : Matrix J J ℂ) o o).re) : ℂ) =
      ((((u * k : K) : Matrix J J ℂ) o o) +
        conj (((u * k : K) : Matrix J J ℂ) o o)) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), hreal, mul_comm]
  rw [hre, hconj, hz]
  simp only [peakKernel, eval₂_add, eval₂_C, eval₂_mul, eval₂_sum, eval₂_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ContinuousMap.evalAlgHom_apply,
    ContinuousMap.const_apply,
    compactOrbitCoordinates, Sum.elim_inr, Sum.elim_inl,
    UnitaryFinitePolynomial.coord_inl_apply, UnitaryFinitePolynomial.coord_inr_apply,
    Matrix.star_apply, ← starRingEnd_apply, Finset.sum_add_distrib]
  ring

open UnitaryFinitePolynomial in
private theorem exists_aeval_peak_convolution (μ : Measure K) [μ.IsHaarMeasure]
    (o : J) (m : ℕ) {f : K → ℂ} (hf : Continuous f) :
    ∃ p : P, ∀ u : K, aeval (compactOrbitCoordinates o u) p =
      ∫ k, (↑(peakHeight o (u * k) ^ m) : ℂ) * f k ∂μ := by
  classical
  let q := peakKernel o ^ m
  let p : P := ∑ d ∈ q.support, monomial d
    (∫ k, q.coeff d k * f k ∂μ)
  refine ⟨p, fun u => ?_⟩
  have hq (k : K) : q.eval₂ (ContinuousMap.evalAlgHom ℂ ℂ k).toRingHom
      (compactOrbitCoordinates o u) = (↑(peakHeight o (u * k) ^ m) : ℂ) := by
    rw [Complex.ofReal_pow, show q = peakKernel o ^ m from rfl, eval₂_pow, eval₂_peakKernel]
  change aeval (compactOrbitCoordinates o u) (∑ d ∈ q.support, monomial d
    (∫ k, q.coeff d k * f k ∂μ)) = _
  rw [map_sum]
  simp_rw [aeval_monomial, ← hq, eval₂_eq, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun d _ => ?_
    let b := ∏ i ∈ d.support, compactOrbitCoordinates o u i ^ d i
    change (∫ k, q.coeff d k * f k ∂μ) * b = ∫ k, (q.coeff d k * b) * f k ∂μ
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => by ring)
  · intro d _
    exact integrable_of_continuous μ (((q.coeff d).continuous.mul continuous_const).mul hf)

open UnitaryFinitePolynomial in
/-- A continuous function invariant on the left under the stabilizer of
the chosen row, with finite-dimensional span of left translates, is a
polynomial in the entries of this row and their conjugates. The finiteness
premise uses the right translates of the function pulled back by inversion. -/
theorem exists_aeval_compactOrbit_of_finiteDimensional (o : J) {f : K → ℂ}
    (hf : Continuous f) [FiniteDimensional ℂ (translateSpan (fun k : K => f k⁻¹))]
    (hinv : ∀ s : K, (∀ j, (s : Matrix J J ℂ) o j = Pi.single (M := fun _ : J => ℂ) o 1 j) →
      ∀ u : K, f (s * u) = f u) :
    ∃ p : P, ∀ u : K, aeval (compactOrbitCoordinates o u) p = f u := by
  classical
  let μ : Measure K := Measure.haar
  let F : K → ℂ := fun u => f u⁻¹
  have hF : Continuous F := hf.comp continuous_inv
  let φ (m : ℕ) (s : K) : ℂ := ↑(peakHeight o s ^ m)
  have hφ (m : ℕ) : Continuous (φ m) :=
    Complex.continuous_ofReal.comp ((peakHeight o).continuous.pow m)
  let T (m : ℕ) (x : K) := ∫ s, φ m s * F (x * s) ∂μ
  let S : Submodule ℂ (K → ℂ) := Submodule.span ℂ (Set.range T)
  have hSV : S ≤ translateSpan F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    exact integral_translate_mem_translateSpan μ hF (hφ m)
  let a : P →ₐ[ℂ] (K → ℂ) :=
    aeval (fun i (u : K) => compactOrbitCoordinates o u⁻¹ i)
  have hSP : S ≤ a.range.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    obtain ⟨p, hp⟩ := exists_aeval_peak_convolution μ o m hF
    refine ⟨p, funext fun x => ?_⟩
    change a p x = T m x
    rw [aeval_compactOrbit_apply o Inv.inv p x, hp]
    change (∫ k, φ m (x⁻¹ * k) * F k ∂μ) = ∫ s, φ m s * F (x * s) ∂μ
    rw [← integral_mul_left_eq_self (fun k => φ m (x⁻¹ * k) * F k) x]
    simp only [inv_mul_cancel_left]
  have hFS : F ∈ S := by
    by_contra hn
    obtain ⟨ℓ, hℓF, hSℓ⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨r, p, c, hℓ⟩ := exists_sum_eval (translateSpan F) ℓ
    let g : C(K, ℂ) :=
      ⟨fun s => ∑ i, c i * F (p i * s), continuous_finsetSum _ fun i _ =>
        continuous_const.mul (hF.comp (continuous_const.mul continuous_id))⟩
    have hg (s : K) (hs : peakHeight o s = 1) : g s = g 1 := by
      have hrow := row_eq_of_peakHeight o s hs
      have hi (u : K) : f (s⁻¹ * u) = f u := by
        have he := hinv s hrow (s⁻¹ * u)
        simpa only [mul_inv_cancel_left] using he.symm
      simp only [g, ContinuousMap.coe_mk, F, mul_inv_rev, inv_one, one_mul, hi]
    have hm (m : ℕ) : ∫ s, φ m s * g s ∂μ = 0 := by
      have hmem : T m ∈ S := Submodule.subset_span ⟨m, rfl⟩
      have h1 : ℓ (T m) = 0 := hSℓ hmem
      rw [hℓ _ (hSV hmem)] at h1
      rw [← h1]
      simp only [g, ContinuousMap.coe_mk, Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun s => by
          change φ m s * (c i * F (p i * s)) = c i * (φ m s * F (p i * s))
          ring)
      · intro i _
        exact integrable_of_continuous μ ((hφ m).mul
          (continuous_const.mul (hF.comp (continuous_const.mul continuous_id))))
    have hpeak : peakHeight o (1 : K) = 1 := by simp [peakHeight]
    have hzero := Langlands.Analysis.complex_eq_zero_of_peak_moments μ (peakHeight o) g
      (peakHeight_mem_Icc o) 1 hpeak hg hm
    apply hℓF
    rw [hℓ _ (self_mem_translateSpan F)]
    simpa [g] using hzero
  obtain ⟨p, hp⟩ := hSP hFS
  refine ⟨p, fun u => ?_⟩
  have hu : a p u⁻¹ = F u⁻¹ := congrFun hp u⁻¹
  rw [aeval_compactOrbit_apply o Inv.inv p u⁻¹, inv_inv] at hu
  simpa [F] using hu

open UnitaryFinitePolynomial in
theorem mem_compactOrbitPolynomialFunctions_of_finiteDimensional (o : J) {f : K → ℂ}
    (hf : Continuous f) [FiniteDimensional ℂ (translateSpan (fun k : K => f k⁻¹))]
    (hinv : ∀ s : K, (∀ j, (s : Matrix J J ℂ) o j = Pi.single (M := fun _ : J => ℂ) o 1 j) →
      ∀ u : K, f (s * u) = f u) :
    f ∈ compactOrbitPolynomialFunctions o := by
  obtain ⟨p, hp⟩ := exists_aeval_compactOrbit_of_finiteDimensional o hf hinv
  refine ⟨p, funext fun u => ?_⟩
  exact (aeval_compactOrbit_apply o id p u).trans (hp u)

end Langlands.Archimedean.RankOneQuadric
