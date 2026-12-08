import Langlands.Representation.Archimedean.ComplexDominanceLimit
import Langlands.Representation.Archimedean.ComplexBlockNonvanishing

/-! # A nonzero leading block coefficient at a cut -/

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff ComplexConjugate

namespace Langlands.Archimedean.ComplexDominance

open ComplexBlockChart ComplexBlockParabolic ComplexBlockLimit ComplexBlockLimitSum
  ComplexBlockNonvanishing ComplexPartialJacquet ComplexJacquetNonvanishing
  ComplexPrincipalSeriesExtension ComplexDuality ComplexGramFormula Langlands.GeneralLinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem isTranslateFinite_restrict {n : ℕ} {f : Langlands.GeneralLinear n ℂ → ℂ}
    (hf : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ))
      (unitaryCompact ℂ n)) :
    IsTranslateFinite (fun κ : Matrix.unitaryGroup (Fin n) ℂ => f (Unitary.toUnits κ)) := by
  rw [mem_kFiniteVectors_iff] at hf
  let R : (Langlands.GeneralLinear n ℂ → ℂ) →ₗ[ℂ] (Matrix.unitaryGroup (Fin n) ℂ → ℂ) :=
    { toFun := fun g κ => g (Unitary.toUnits κ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S := Submodule.span ℂ (Set.range fun κ : unitaryCompact ℂ n =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ) (κ : Langlands.GeneralLinear n ℂ) f)
  have : FiniteDimensional ℂ S := hf
  unfold IsTranslateFinite
  apply Submodule.finiteDimensional_of_le (S₂ := S.map R)
  rw [Submodule.span_le]
  rintro _ ⟨κ, rfl⟩
  let κ' : unitaryCompact ℂ n := ⟨Unitary.toUnits κ, κ.2⟩
  refine Submodule.mem_map.mpr
    ⟨_, Submodule.subset_span (Set.mem_range_self κ'), ?_⟩
  ext x
  change f (Unitary.toUnits x * Unitary.toUnits κ) = f (Unitary.toUnits (x * κ))
  rw [map_mul]

set_option maxHeartbeats 800000 in
private theorem exists_bumped_vectors {a k : ℕ} {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ}
    (hχ : IsPhasePower χ e)
    {u : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hu : u ∈ kFiniteFunctions (principalSeries ℂ (a + (k + 1)) (dualChar χ))
      (unitaryCompact ℂ (a + (k + 1)))) :
    ∃ v ∈ principalSeries ℂ (a + (k + 1)) χ,
      (∀ κ ∈ unitaryCompact ℂ (a + (k + 1)), v κ = star (u κ)) ∧
      ∃ h : ℕ → Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ,
        (∀ N, h N ∈ kFiniteFunctions (principalSeries ℂ (a + (k + 1)) χ)
          (unitaryCompact ℂ (a + (k + 1)))) ∧
        ∀ N y, h N y = (↑(bumpQ (m := a + k) a y ^ N) : ℂ) * v y := by
  let n := a + (k + 1)
  have hpair (i : ℕ) (z : ℂˣ) : χ i z * dualChar χ i z = 1 :=
    mul_inv_cancel₀ (hχ.ne_zero i z)
  have hs (i : ℕ) (z : ℂˣ) : Complex.normSq (χ i z) =
      Complex.normSq (z : ℂ) ^ (2 * (e i).re) := by
    simpa [dualChar, Complex.neg_re, mul_neg] using
      ComplexJacquetKernel.normSq_dualChar hχ.dual i z
  let v := partner (fun i => 2 * (e i).re) u
  have hv : v ∈ principalSeries ℂ n χ := partner_mem_principalSeries hpair hs hu.1
  have hvfin : v ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ))
      (unitaryCompact ℂ n) :=
    partner_mem_kFiniteVectors (fun i => 2 * (e i).re) (Submodule.mem_inf.mp hu).2
  have hvK : ∀ κ ∈ unitaryCompact ℂ n, v κ = star (u κ) := by
    intro κ hκ
    simp [v, partner, gramWeight_unitary _ hκ]
  let φ (N : ℕ) (κ : Matrix.unitaryGroup (Fin n) ℂ) : ℂ :=
    v (Unitary.toUnits κ) * (↑(minorSq a (κ : Matrix (Fin n) (Fin n) ℂ)) : ℂ) ^ N
  let h (N : ℕ) := extension (GramFormula.shiftedExponent n e) (φ N)
  have hmem (N : ℕ) : h N ∈ kFiniteFunctions (principalSeries ℂ n χ) (unitaryCompact ℂ n) := by
    have hc : Continuous (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →
        Langlands.GeneralLinear n ℂ) := by
      rw [Units.continuous_iff]
      exact ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩
    have hcφ : Continuous (φ N) :=
      (hv.1.continuous.comp hc).mul
        ((Complex.continuous_ofReal.comp ((continuous_minorSq a).comp continuous_subtype_val)).pow N)
    have hvφ : IsTranslateFinite
        (fun κ : Matrix.unitaryGroup (Fin n) ℂ => v (Unitary.toUnits κ)) :=
      isTranslateFinite_restrict hvfin
    have hbφ : IsTranslateFinite (fun κ : Matrix.unitaryGroup (Fin n) ℂ =>
        (↑(minorSq a (κ : Matrix (Fin n) (Fin n) ℂ)) : ℂ) ^ N) :=
      isTranslateFinite_pow (isTranslateFinite_minorSq (n := n) a) N
    have hfφ : IsTranslateFinite (φ N) := isTranslateFinite_mul hvφ hbφ
    refine extension_mem_kFiniteFunctions (φ := φ N) e hχ.eq hcφ hfφ ?_
    intro d κ
    have heq : Unitary.toUnits (phaseMatrix d) =
        (Iwasawa.diagonalUnits (fun i => phaseUnit (d i)) : Langlands.GeneralLinear n ℂ) :=
      Units.ext rfl
    have hvphase := hv.2 (fun i => phaseUnit (d i)) 1 (Unitary.toUnits κ)
    simp only [OneMemClass.coe_one, mul_one] at hvphase
    simp only [φ]
    rw [map_mul, heq, hvphase, minorSq_phaseMatrix, mul_assoc]
  refine ⟨v, hv, hvK, h, hmem, fun N y => ?_⟩
  obtain ⟨z, w, κ, hκ, rfl⟩ := exists_diagonalUnits_mul_upperUnipotent_mul_unitary y
  let κ' : Matrix.unitaryGroup (Fin n) ℂ := ⟨(κ : Matrix (Fin n) (Fin n) ℂ), hκ⟩
  have hκ' : Unitary.toUnits κ' = κ := Units.ext rfl
  have hhκ : h N κ = φ N κ' := by
    rw [← hκ']
    exact extension_unitary _ _ _
  rw [(hmem N).1.2 z w κ, hv.2 z w κ, hhκ]
  erw [bumpQ_iwasawa (m := a + k) z w hκ]
  simp only [φ, Complex.ofReal_pow]
  erw [hκ']
  change _ * (v κ * (↑(minorSq a (κ : Matrix (Fin n) (Fin n) ℂ)) : ℂ) ^ N) = _
  ring

set_option maxHeartbeats 1600000 in
/-- A dual vector nonzero at the identity has a nonzero leading block coefficient against some
compact-finite vector of the ordered principal series. -/
theorem exists_blockTerm_ne_zero {a k : ℕ} {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ}
    (hχ : IsPhasePower χ e) (hord : ∀ l < a + k, (e (l + 1)).re ≤ (e l).re)
    {u : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hu : u ∈ kFiniteFunctions (principalSeries ℂ (a + (k + 1)) (dualChar χ))
      (unitaryCompact ℂ (a + (k + 1)))) (hu1 : u 1 ≠ 0) :
    ∃ h ∈ kFiniteFunctions (principalSeries ℂ (a + (k + 1)) χ)
      (unitaryCompact ℂ (a + (k + 1))), blockTerm (a := a) (k := k) u h ≠ 0 := by
  obtain ⟨v, hv, hvK, h, hh, hbump⟩ := exists_bumped_vectors (a := a) (k := k) hχ hu
  have huc : Continuous u := hu.1.1.continuous
  have hvc : Continuous v := hv.1.continuous
  obtain ⟨Cu, hCu⟩ := exists_bound_unitaryCompact huc
  obtain ⟨Cv, hCv⟩ := exists_bound_unitaryCompact hvc
  let K := unitaryCompact ℂ a × unitaryCompact ℂ (k + 1)
  let XSpace := Fin (k + 1) → Fin a → ℂ
  let μ : Measure K := (unitaryHaar a).prod (unitaryHaar (k + 1))
  let D (p : K) := blockDiagGL (p.1 : Langlands.GeneralLinear a ℂ)
    (p.2 : Langlands.GeneralLinear (k + 1) ℂ)
  let y (p : K) (X : XSpace) := blockLowerGL (a := a) (k := k + 1) (Matrix.of X) * D p
  have hDc : Continuous D := (continuous_blockDiagGL (a := a) (k := k + 1)).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hDK (p : K) : D p ∈ unitaryCompact ℂ (a + (k + 1)) :=
    blockDiagGL_mem_unitaryCompact p.1.2 p.2.2
  have hyc : Continuous (fun p : K × XSpace => y p.1 p.2) :=
    ((continuous_blockLowerGL (a := a) (k := k + 1)).comp continuous_snd).mul
      (hDc.comp continuous_fst)
  let A (N : ℕ) : ℂ := ↑(((N + M₀ a k : ℕ) : ℝ) ^ ((k + 1) * a))
  let F (N : ℕ) (p : K) : ℂ := A N * (u (D p) * ∫ X : XSpace, h (N + M₀ a k) (y p X))
  let L (p : K) : ℝ := cG a k * Complex.normSq (u (D p))
  have hchart (N : ℕ) (p : K) (X : XSpace) :
      h (N + M₀ a k) (y p X) = (↑((detF X ^ (N + M₀ a k))⁻¹) : ℂ) * v (y p X) := by
    have hQ : bumpQ (m := a + k) a (y p X) = (detF X)⁻¹ :=
      bumpQ_chart (a := a) (k := k) X p.1.2 p.2.2
    rw [hbump, hQ, inv_pow]
  have hF (N : ℕ) (p : K) :
      F N p = u (D p) * (A N * ∫ X : XSpace,
        (↑((detF X ^ (N + M₀ a k))⁻¹) : ℂ) * v (y p X)) := by
    change A N * (u (D p) * ∫ X : XSpace, h (N + M₀ a k) (y p X)) = _
    rw [funext (hchart N p), mul_left_comm]
  have hHc (p : K) : Continuous (fun X : XSpace => v (y p X)) := by
    have hcp : Continuous (fun X : XSpace => (p, X)) := continuous_const.prodMk continuous_id
    have hvy : Continuous (fun q : K × XSpace => v (y q.1 q.2)) := hvc.comp hyc
    change Continuous ((fun q : K × XSpace => v (y q.1 q.2)) ∘ fun X : XSpace => (p, X))
    exact hvy.comp hcp
  have hHb (p : K) (X : XSpace) : ‖v (y p X)‖ ≤ Cv :=
    norm_chart_le_of_ordered (a := a) (k := k) hχ hord hv hCv (Matrix.of X) (hDK p)
  have hlim (p : K) : Tendsto (fun N => F N p) atTop (𝓝 (↑(L p) : ℂ)) := by
    have ht := (tendsto_concentrate (a := a) (k := k)
      (H := fun X : XSpace => v (y p X)) (hHc p) (hHb p)).const_mul (u (D p))
    have heq : u (D p) * ((cG a k : ℂ) * v (y p 0)) = (↑(L p) : ℂ) := by
      change u (D p) * ((cG a k : ℂ) * v (y p 0)) = ↑(cG a k * Complex.normSq (u (D p)))
      rw [show y p 0 = D p by simp [y, blockLowerGL_zero], hvK _ (hDK p),
        Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      change u (D p) * ((cG a k : ℂ) * star (u (D p))) =
        (cG a k : ℂ) * (star (u (D p)) * u (D p))
      ring
    rw [← heq]
    simpa only [hF, A] using ht
  let C := Cu * ∫ Y : XSpace, Cv * bnd a k Y
  have hb (N : ℕ) (p : K) : ‖F N p‖ ≤ C := by
    rw [hF, norm_mul]
    have hbound := norm_concentrate_le (a := a) (k := k)
      (H := fun X : XSpace => v (y p X)) (hHb p) N
    exact mul_le_mul (hCu _ (hDK p)) hbound (norm_nonneg _)
      ((norm_nonneg _).trans (hCu _ (hDK p)))
  have hm (N : ℕ) : AEStronglyMeasurable (F N) μ := by
    have hI : AEStronglyMeasurable (fun p : K => ∫ X : XSpace, h (N + M₀ a k) (y p X)) μ :=
      AEStronglyMeasurable.integral_prod_right'
        (((hh (N + M₀ a k)).1.1.continuous.comp hyc).aestronglyMeasurable)
    exact aestronglyMeasurable_const.mul ((huc.comp hDc).aestronglyMeasurable.mul hI)
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : K => C)
    hm (integrable_const _) (fun N => ae_of_all _ (hb N)) (ae_of_all _ hlim)
  have hL : 0 < ∫ p, L p ∂μ := by
    have hLc : Continuous L := continuous_const.mul
      (Complex.continuous_normSq.comp (huc.comp hDc))
    have hL0 : 0 ≤ L := fun p => mul_nonneg cG_pos.le (Complex.normSq_nonneg _)
    have hL1 : L (1, 1) ≠ 0 := by
      simpa only [L, D, OneMemClass.coe_one, ComplexBlockDual.blockDiagGL_one_one] using
        (mul_pos cG_pos (Complex.normSq_pos.mpr hu1)).ne'
    exact hLc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace L) hL0 hL1
  by_contra! hzero
  have hz (N : ℕ) : ∫ p, F N p ∂μ = 0 := by
    have hFi : Integrable (F N) μ := Integrable.mono' (integrable_const C) (hm N) (ae_of_all _ (hb N))
    rw [integral_prod (F N) hFi]
    simp only [F, integral_const_mul]
    change A N * blockTerm (a := a) (k := k) u (h (N + M₀ a k)) = 0
    rw [hzero _ (hh _), mul_zero]
  simp_rw [hz, integral_complex_ofReal] at ht
  exact (Complex.ofReal_ne_zero.mpr hL.ne') (tendsto_nhds_unique ht tendsto_const_nhds)

end Langlands.Archimedean.ComplexDominance
