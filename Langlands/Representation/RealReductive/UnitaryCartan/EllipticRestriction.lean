import Langlands.Representation.RealReductive.UnitaryCartan.NonEllipticVanishing
import Langlands.Representation.RealReductive.UnitaryCartan.SingularNull
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Restriction of integrals to the elliptic set

The ellipticity and the regularity of a point of `G = productUnitaryGroup ι n p` depend only on
the coefficients `χ(g)` of the characteristic polynomials of its factors. This file defines the
corresponding closed sets of coefficient families (`ellipticCoeffs`, `singularCoeffs`) and shows
that, for a continuous compactly supported `h` with the smooth form of the non-elliptic vanishing
(`HasSmoothNonEllipticCoeffVanishing`), `∫_G h · (Θ ∘ χ)` is the integral over the elliptic points
for every smooth `Θ` (`integral_eq_setIntegral_elliptic`).
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Set Filter _root_.Polynomial
open scoped _root_.Topology ContDiff _root_.Polynomial

noncomputable section

section Coefficients

variable {n : ℕ}

/-- The monic polynomial `X ^ n + ∑_{k < n} z_k X ^ k` of degree `n` with lower coefficients
`z`. -/
def coeffPolynomial (z : Fin n → ℂ) : ℂ[X] :=
  X ^ n + ∑ k : Fin n, C (z k) * X ^ (k : ℕ)

theorem coeffPolynomial_monic (z : Fin n → ℂ) : (coeffPolynomial z).Monic :=
  monic_X_pow_add (degree_sum_fin_lt z)

theorem natDegree_coeffPolynomial (z : Fin n → ℂ) : (coeffPolynomial z).natDegree = n := by
  have h : (coeffPolynomial z).degree = n := by
    rw [coeffPolynomial, degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    exact degree_sum_fin_lt z
  exact natDegree_eq_of_degree_eq_some h

theorem charpoly_eq_coeffPolynomial (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly = coeffPolynomial (fun k : Fin n => A.charpoly.coeff k) := by
  have hd : A.charpoly.natDegree = n := by simp
  conv_lhs => rw [(Matrix.charpoly_monic A).as_sum, hd]
  rw [coeffPolynomial, Finset.sum_range (fun i => C (A.charpoly.coeff i) * X ^ i)]

theorem continuous_coeff_coeffPolynomial (k : ℕ) :
    Continuous fun z : Fin n → ℂ => (coeffPolynomial z).coeff k := by
  simp only [coeffPolynomial, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow]
  refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
  by_cases h : k = (i : ℕ)
  · simpa [h] using continuous_apply i
  · simpa [h] using continuous_const

/-- The resultant of two polynomials depending continuously on a parameter through their
coefficients depends continuously on it. -/
theorem continuous_resultant_of_continuous_coeff {Y : Type*} [TopologicalSpace Y]
    {F H : Y → ℂ[X]} (hF : ∀ k, Continuous fun y => (F y).coeff k)
    (hH : ∀ k, Continuous fun y => (H y).coeff k) (m l : ℕ) :
    Continuous fun y => resultant (F y) (H y) m l := by
  unfold resultant
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  cases j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hH _
    · exact continuous_const
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hF _
    · exact continuous_const

theorem roots_nodup_coeffPolynomial_iff (z : Fin n → ℂ) :
    (coeffPolynomial z).roots.Nodup ↔
      resultant (coeffPolynomial z) (derivative (coeffPolynomial z)) n (n - 1) ≠ 0 := by
  have h1 := natDegree_coeffPolynomial z
  have h2 : (derivative (coeffPolynomial z)).natDegree = n - 1 := by
    rw [natDegree_derivative, h1]
  have hres := resultant_eq_zero_iff (f := coeffPolynomial z) (g := derivative (coeffPolynomial z))
  rw [h1, h2] at hres
  have hne : coeffPolynomial z ≠ 0 := (coeffPolynomial_monic z).ne_zero
  rw [nodup_roots_iff_of_splits hne (IsAlgClosed.splits _), Ne, hres]
  simp only [Separable, ne_eq, hne, not_false_eq_true, true_or, true_and, not_not]

/-- A lower bound for a product of differences, factor by factor. -/
theorem pow_card_le_norm_prod_sub (w : ℂ) {ε : ℝ} (hε : 0 ≤ ε) (s : Multiset ℂ)
    (hs : ∀ r ∈ s, ε ≤ ‖w - r‖) : ε ^ Multiset.card s ≤ ‖(s.map fun r => w - r).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (pow_nonneg hε _) (norm_nonneg _)

end Coefficients

section Sets

variable (ι : Type*) [Fintype ι] (n : ℕ)

/-- The coefficient families all of whose monic polynomials have all roots on the unit
circle. -/
def ellipticCoeffs : Set (ι → Fin n → ℂ) :=
  {z | ∀ i, ∀ w ∈ (coeffPolynomial (z i)).roots, ‖w‖ = 1}

/-- The coefficient families one of whose monic polynomials has a repeated root. -/
def singularCoeffs : Set (ι → Fin n → ℂ) :=
  {z | ∃ i, ¬ (coeffPolynomial (z i)).roots.Nodup}

variable {ι n}

theorem isClosed_singularCoeffs : IsClosed (singularCoeffs ι n) := by
  have : singularCoeffs ι n = ⋃ i, (fun z : ι → Fin n → ℂ =>
      resultant (coeffPolynomial (z i)) (derivative (coeffPolynomial (z i))) n (n - 1)) ⁻¹'
        {0} := by
    ext z
    simp [singularCoeffs, roots_nodup_coeffPolynomial_iff]
  rw [this]
  refine isClosed_iUnion_of_finite fun i => IsClosed.preimage ?_ isClosed_singleton
  refine continuous_resultant_of_continuous_coeff (fun k => ?_) (fun k => ?_) _ _
  · exact (continuous_coeff_coeffPolynomial k).comp (continuous_apply i)
  · simp only [coeff_derivative]
    exact ((continuous_coeff_coeffPolynomial (k + 1)).comp (continuous_apply i)).mul
      continuous_const

omit [Fintype ι] in
theorem isClosed_ellipticCoeffs : IsClosed (ellipticCoeffs ι n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  simp only [ellipticCoeffs, mem_compl_iff, mem_ofPred_eq, not_forall] at hz
  obtain ⟨i, w, hw, hw1⟩ := hz
  set ε := |‖w‖ - 1| with hε
  have hεpos : 0 < ε := abs_pos.2 (sub_ne_zero.2 hw1)
  have hcont : Continuous fun z' : ι → Fin n → ℂ => (coeffPolynomial (z' i)).eval w := by
    have : (fun z' : ι → Fin n → ℂ => (coeffPolynomial (z' i)).eval w) =
        fun z' => w ^ n + ∑ k : Fin n, z' i k * w ^ (k : ℕ) := by
      funext z'
      simp [coeffPolynomial, eval_finsetSum]
    rw [this]
    exact continuous_const.add (continuous_finsetSum _ fun k _ => by fun_prop)
  have h0 : (coeffPolynomial (z i)).eval w = 0 :=
    (mem_roots (coeffPolynomial_monic _).ne_zero).1 hw
  have hev : ∀ᶠ z' in 𝓝 z, ‖(coeffPolynomial (z' i)).eval w‖ < ε ^ n := by
    have := (hcont.tendsto z).norm
    rw [h0, norm_zero] at this
    exact this.eventually (gt_mem_nhds (pow_pos hεpos n))
  filter_upwards [hev] with z' hz'
  simp only [ellipticCoeffs, mem_compl_iff, mem_ofPred_eq]
  intro hall
  have hP : (coeffPolynomial (z' i)).Monic := coeffPolynomial_monic (z' i)
  have hcard : Multiset.card (coeffPolynomial (z' i)).roots =
      (coeffPolynomial (z' i)).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hprod : (coeffPolynomial (z' i)).eval w =
      ((coeffPolynomial (z' i)).roots.map fun r => w - r).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  have hle : ε ^ n ≤ ‖(coeffPolynomial (z' i)).eval w‖ := by
    rw [hprod]
    have h := pow_card_le_norm_prod_sub w hεpos.le (coeffPolynomial (z' i)).roots
      fun r hr => by
        rw [hε]
        calc |‖w‖ - 1| = |‖w‖ - ‖r‖| := by rw [hall i r hr]
          _ ≤ ‖w - r‖ := abs_norm_sub_norm_le w r
    rwa [hcard, natDegree_coeffPolynomial] at h
  exact absurd hz' (not_lt.2 hle)

end Sets

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p

omit [Fintype ι] [DecidableEq ι] in
theorem charpolyCoeffs_mem_ellipticCoeffs_iff (g : G) :
    charpolyCoeffs ι n p g ∈ ellipticCoeffs ι n ↔ IsEllipticPoint ι n p g := by
  have h : ∀ i, coeffPolynomial (charpolyCoeffs ι n p g i) = (unitaryMatrices ι n p g i).charpoly :=
    fun i => (charpoly_eq_coeffPolynomial _).symm
  simp only [ellipticCoeffs, IsEllipticPoint, mem_ofPred_eq, h]

omit [Fintype ι] [DecidableEq ι] in
theorem charpolyCoeffs_mem_singularCoeffs_iff (g : G) :
    charpolyCoeffs ι n p g ∈ singularCoeffs ι n ↔ ¬ IsRegularPoint ι n p g := by
  have h : ∀ i, coeffPolynomial (charpolyCoeffs ι n p g i) = (unitaryMatrices ι n p g i).charpoly :=
    fun i => (charpoly_eq_coeffPolynomial _).symm
  simp only [singularCoeffs, IsRegularPoint, mem_ofPred_eq, h, not_forall]

variable (ι n p) in
/-- The vanishing of `∫_G f · (φ ∘ χ) dμG` for all smooth `φ` whose topological support meets
the characteristic polynomial coefficients `χ(G)` only at regular non-elliptic points. -/
def HasSmoothNonEllipticCoeffVanishing (μG : Measure G) (f : G → ℂ) : Prop :=
  ∀ φ : (ι → Fin n → ℂ) → ℂ, ContDiff ℝ ∞ φ →
    (∀ g : G, charpolyCoeffs ι n p g ∈ tsupport φ →
      IsRegularPoint ι n p g ∧ ¬ IsEllipticPoint ι n p g) →
    ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG = 0

omit [DecidableEq ι] in
theorem HasNonEllipticCoeffVanishing.smooth {μG : Measure G} {f : G → ℂ}
    (h : HasNonEllipticCoeffVanishing ι n p μG f) :
    HasSmoothNonEllipticCoeffVanishing ι n p μG f :=
  fun φ hφ hs => h φ hφ.continuous hs

omit [DecidableEq ι] in
/-- For a continuous compactly supported `h` with the smooth non-elliptic vanishing property and
a smooth `Θ`, the integral of `h · (Θ ∘ χ)` over `G` equals its integral over the elliptic
points. -/
theorem integral_eq_setIntegral_elliptic (μG : Measure G) [μG.IsHaarMeasure] {h : G → ℂ}
    (hc : Continuous h) (hcs : HasCompactSupport h)
    (hv : HasSmoothNonEllipticCoeffVanishing ι n p μG h)
    {Θ : (ι → Fin n → ℂ) → ℂ} (hΘ : ContDiff ℝ ∞ Θ) :
    ∫ g, h g * Θ (charpolyCoeffs ι n p g) ∂μG =
      ∫ g in {g | IsEllipticPoint ι n p g}, h g * Θ (charpolyCoeffs ι n p g) ∂μG := by
  have hχ : Continuous (charpolyCoeffs ι n p) := continuous_charpolyCoeffs
  set F : G → ℂ := fun g => h g * Θ (charpolyCoeffs ι n p g) with hFdef
  have hFc : Continuous F := hc.mul (hΘ.continuous.comp hχ)
  have hFi : Integrable F μG :=
    hFc.integrable_of_hasCompactSupport (hcs.mul_right (f' := fun g => Θ (charpolyCoeffs ι n p g)))
  set U : Set (ι → Fin n → ℂ) := (ellipticCoeffs ι n ∪ singularCoeffs ι n)ᶜ with hUdef
  have hUo : IsOpen U := (isClosed_ellipticCoeffs.union isClosed_singularCoeffs).isOpen_compl
  have hUm : MeasurableSet (charpolyCoeffs ι n p ⁻¹' U) := (hUo.preimage hχ).measurableSet
  obtain ⟨b, hbs, hbd, hbr⟩ := hUo.exists_contDiff_support_eq (n := ⊤)
  have hb0 : ∀ z, 0 ≤ b z := fun z => (hbr (mem_range_self z)).1
  set φ : ℕ → (ι → Fin n → ℂ) → ℂ := fun j z =>
    ((Real.smoothTransition (2 * ((j : ℝ) + 1) * b z - 1) : ℝ) : ℂ) with hφdef
  have hφd : ∀ j, ContDiff ℝ ∞ (φ j) := by
    intro j
    have h1 : ContDiff ℝ ∞ fun z => 2 * ((j : ℝ) + 1) * b z - 1 :=
      (contDiff_const.mul hbd).sub contDiff_const
    exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp h1)
  have hφs : ∀ j, tsupport (φ j) ⊆ U := by
    intro j
    have hpos : (0 : ℝ) < 2 * ((j : ℝ) + 1) := by positivity
    have hsub : Function.support (φ j) ⊆ {z | 1 / (2 * ((j : ℝ) + 1)) ≤ b z} := by
      intro z hz
      by_contra hlt
      simp only [mem_ofPred_eq, not_le] at hlt
      apply hz
      simp only [hφdef, Complex.ofReal_eq_zero]
      apply Real.smoothTransition.zero_of_nonpos
      rw [lt_div_iff₀ hpos] at hlt
      linarith
    refine (closure_minimal hsub (isClosed_le continuous_const hbd.continuous)).trans ?_
    intro z hz
    rw [← hbs]
    have hpos' : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
    exact (lt_of_lt_of_le hpos' hz).ne'
  have hzero : ∀ j, ∫ g, F g * φ j (charpolyCoeffs ι n p g) ∂μG = 0 := by
    intro j
    have := hv (fun z => Θ z * φ j z) (hΘ.mul (hφd j)) ?_
    · simpa [hFdef, mul_assoc] using this
    intro g hg
    have hU : charpolyCoeffs ι n p g ∈ U := hφs j (tsupport_mul_subset_right hg)
    simp only [hUdef, mem_compl_iff, mem_union, not_or] at hU
    exact ⟨not_not.1 fun h' => hU.2 ((charpolyCoeffs_mem_singularCoeffs_iff g).2 h'),
      fun h' => hU.1 ((charpolyCoeffs_mem_ellipticCoeffs_iff g).2 h')⟩
  have hlim : Tendsto (fun j => ∫ g, F g * φ j (charpolyCoeffs ι n p g) ∂μG) atTop
      (𝓝 (∫ g, (charpolyCoeffs ι n p ⁻¹' U).indicator F g ∂μG)) := by
    refine tendsto_integral_of_dominated_convergence (fun g => ‖F g‖) (fun j => ?_) hFi.norm
      (fun j => Filter.Eventually.of_forall fun g => ?_) (Filter.Eventually.of_forall fun g => ?_)
    · exact (hFc.mul ((hφd j).continuous.comp hχ)).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      simp only [hφdef, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · by_cases hg : charpolyCoeffs ι n p g ∈ U
      · rw [indicator_of_mem (show g ∈ charpolyCoeffs ι n p ⁻¹' U from hg)]
        have hbpos : 0 < b (charpolyCoeffs ι n p g) := by
          have : charpolyCoeffs ι n p g ∈ Function.support b := by rw [hbs]; exact hg
          exact lt_of_le_of_ne (hb0 _) (Ne.symm this)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / b (charpolyCoeffs ι n p g))
        rw [div_lt_iff₀ hbpos] at hN
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with j hj
        have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
        have h1 : 1 ≤ 2 * ((j : ℝ) + 1) * b (charpolyCoeffs ι n p g) - 1 := by
          nlinarith [mul_le_mul_of_nonneg_right hj' hbpos.le]
        simp [hφdef, Real.smoothTransition.one_of_one_le h1]
      · rw [indicator_of_notMem (show g ∉ charpolyCoeffs ι n p ⁻¹' U from hg)]
        have hb : b (charpolyCoeffs ι n p g) = 0 := by
          rw [← Function.notMem_support, hbs]; exact hg
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun j => ?_)
        simp [hφdef, hb, Real.smoothTransition.zero_of_nonpos]
  have hU0 : ∫ g in charpolyCoeffs ι n p ⁻¹' U, F g ∂μG = 0 := by
    rw [← integral_indicator hUm]
    refine tendsto_nhds_unique hlim ?_
    simp only [hzero]
    exact tendsto_const_nhds
  have hsplit := integral_add_compl hUm hFi
  rw [hU0, zero_add] at hsplit
  rw [← hsplit]
  refine setIntegral_congr_set ?_
  have hset : (charpolyCoeffs ι n p ⁻¹' U)ᶜ =
      {g | IsEllipticPoint ι n p g} ∪ {g | ¬ IsRegularPoint ι n p g} := by
    ext g
    simp only [hUdef, preimage_compl, compl_compl, preimage_union, mem_preimage, mem_union,
      mem_ofPred_eq, charpolyCoeffs_mem_ellipticCoeffs_iff, charpolyCoeffs_mem_singularCoeffs_iff]
  rw [hset]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (measure_setOf_not_isRegularPoint μG))

end

end Langlands.RealReductive
