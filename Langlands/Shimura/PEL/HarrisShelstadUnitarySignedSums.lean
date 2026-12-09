import Langlands.Shimura.PEL.HarrisShelstadUnitaryStableSums
import Langlands.Shimura.PEL.HarrisKottwitzStableMeasureIndependence

/-!
# Rescaling the trace density of Harris stable class measures

Multiplying every centralizer measure of a Harris stable class package by `b > 0` (and every
quotient measure by `b⁻¹`) gives a package of trace-density scale `b` times the original one.
The stable orbital integral is divided by `b` and the compact-form volume is multiplied by `b`,
so the volume-weighted stable orbital integral is unchanged.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Filter Set
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical NNReal ContDiff Topology TensorProduct Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open Langlands.RealReductive

section Compatible

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {H : Subgroup G} [MeasurableSpace H]
  [MeasurableMul H] [MeasurableSpace (LeftQuotient H)]
  {μ : Measure G} {η : Measure H} [IsMulRightInvariant η]
  {ν : Measure (LeftQuotient H)}

/-- Multiplying the subgroup measure by `b ≠ 0` and the quotient measure by `b⁻¹` preserves
compatibility with the same ambient measure. -/
theorem isCompatible_nnreal_smul_subgroup (h : IsCompatible H μ η ν) (b : ℝ≥0) (hb : b ≠ 0) :
    IsCompatible H μ (b • η) (b⁻¹ • ν) := by
  have havg (f : G → ℂ) : quotientAverage H (b • η) f = b • quotientAverage H η f := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientAverage_mk, Pi.smul_apply, quotientAverage_mk, integral_smul_nnreal_measure]
  refine ⟨?_, ?_, fun g => (h.right_invariant g).smul_measure b⁻¹, ?_, ?_⟩
  · intro hn
    apply h.nonzero
    rw [← inv_smul_smul₀ (inv_ne_zero hb) ν, hn, smul_zero]
  · let : ν.Regular := h.regular
    infer_instance
  · intro f hf hs
    rw [havg]
    change Integrable (fun q => (b : ℝ) • quotientAverage H η f q) (b⁻¹ • ν)
    exact ((h.averaging_integrable f hf hs).smul (b : ℝ)).smul_measure_nnreal
  · intro f hf hs
    rw [havg, integral_smul_nnreal_measure]
    change (↑(b⁻¹ : ℝ≥0) : ℝ) • (∫ q, (b : ℝ) • quotientAverage H η f q ∂ν) = _
    rw [integral_smul (b : ℝ), smul_smul, NNReal.coe_inv,
      inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hb), one_smul, h.integral_formula f hf hs]

end Compatible

section DiagonalSignature

variable {n : ℕ}

/-- A diagonal matrix has an eigenvector of eigenvalue `z` with negative signature norm exactly
when `z` is one of its diagonal entries in the negative block of the signature. -/
theorem exists_signatureNegative_eigenvector_diagonal_iff (e : Fin n → ℂ) (r : ℕ) (z : ℂ) :
    (∃ x : Fin n → ℂ, Matrix.diagonal e *ᵥ x = z • x ∧
      (dotProduct (star x) (signatureMatrix n r *ᵥ x)).re < 0) ↔
      ∃ l : Fin n, r ≤ l.val ∧ e l = z := by
  constructor
  · rintro ⟨x, hx, hneg⟩
    by_contra hno
    push Not at hno
    have hzero (l : Fin n) (hl : r ≤ l.val) : x l = 0 := by
      have h := congrFun hx l
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
      have hne : e l - z ≠ 0 := sub_ne_zero.mpr (hno l hl)
      have h0 : (e l - z) * x l = 0 := by rw [sub_mul, h, sub_self]
      exact (mul_eq_zero.mp h0).resolve_left hne
    apply (not_lt.mpr _) hneg
    unfold signatureMatrix
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i.val < r
    · rw [ite_eq_left hi, one_mul, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      nlinarith [sq_nonneg (x i).re, sq_nonneg (x i).im]
    · rw [hzero i (not_lt.mp hi)]
      simp
  · rintro ⟨l, hl, hel⟩
    refine ⟨Pi.single l 1, ?_, ?_⟩
    · funext i
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = l
      · rw [hi]
        simp [hel]
      · simp [hi]
    · unfold signatureMatrix
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      rw [Finset.sum_eq_single l]
      · simp [not_lt.mpr hl]
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ l) h

/-- For a diagonal matrix whose entries have the same absolute value, and the signature
`(n - 1, 1)` or `(n, 0)`, the signature contributions of the eigenvalues add up to the number
of pairs `k < r ≤ l` of equal diagonal entries. -/
theorem sum_signatureContribution_diagonal (e : Fin n → ℂ) (m : ℝ)
    (hm : ∀ k, Complex.normSq (e k) = m) (r : ℕ) (hr : r = n - 1 ∨ r = n) :
    (∑ z ∈ (Matrix.diagonal e).charpoly.roots.toFinset,
      if Complex.normSq z = m then
        if ∃ x : Fin n → ℂ, Matrix.diagonal e *ᵥ x = z • x ∧
          (dotProduct (star x) (signatureMatrix n r *ᵥ x)).re < 0
        then (Matrix.diagonal e).charpoly.rootMultiplicity z - 1 else 0
      else 0) =
    ∑ kl : Fin n × Fin n, if kl.1.val < r ∧ r ≤ kl.2.val ∧ e kl.1 = e kl.2 then 1 else 0 := by
  have hroots : (Matrix.diagonal e).charpoly.roots = Finset.univ.val.map e := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (e i))]
    simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton]
  have hmult (z : ℂ) : (Matrix.diagonal e).charpoly.rootMultiplicity z =
      (Finset.univ.filter fun k => z = e k).card := by
    rw [← Polynomial.count_roots, hroots, Multiset.count_map, Finset.card_def,
      Finset.filter_val]
  have hroot_mem (z : ℂ) : z ∈ (Matrix.diagonal e).charpoly.roots.toFinset ↔ ∃ k, e k = z := by
    rw [Multiset.mem_toFinset, hroots, Multiset.mem_map]
    simp
  have hterm : ∀ z ∈ (Matrix.diagonal e).charpoly.roots.toFinset,
      (if Complex.normSq z = m then
        if ∃ x : Fin n → ℂ, Matrix.diagonal e *ᵥ x = z • x ∧
          (dotProduct (star x) (signatureMatrix n r *ᵥ x)).re < 0
        then (Matrix.diagonal e).charpoly.rootMultiplicity z - 1 else 0
      else 0) =
      if ∃ l : Fin n, r ≤ l.val ∧ e l = z then
        (Finset.univ.filter fun k => z = e k).card - 1 else 0 := by
    intro z hz
    obtain ⟨k, rfl⟩ := (hroot_mem z).mp hz
    rw [ite_eq_left (hm k), hmult]
    simp only [exists_signatureNegative_eigenvector_diagonal_iff]
  rw [Finset.sum_congr rfl hterm]
  rcases hr with rfl | hr
  · cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hl (z : ℂ) : (∃ l : Fin (k + 1), k ≤ l.val ∧ e l = z) ↔ e (Fin.last k) = z := by
        constructor
        · rintro ⟨l, hlk, rfl⟩
          rw [show l = Fin.last k from Fin.ext (by have := l.isLt; rw [Fin.val_last]; omega)]
        · intro h
          exact ⟨Fin.last k, by rw [Fin.val_last], h⟩
      simp only [hl]
      rw [Finset.sum_ite_eq, ite_eq_left ((hroot_mem _).mpr ⟨_, rfl⟩), Fintype.sum_prod_type]
      have hinner (a : Fin (k + 1)) :
          (∑ b : Fin (k + 1), if a.val < k ∧ k ≤ b.val ∧ e a = e b then 1 else 0) =
            if a.val < k ∧ e a = e (Fin.last k) then 1 else 0 := by
        rw [Fin.sum_univ_castSucc]
        have hcs (b : Fin k) : ¬ (a.val < k ∧ k ≤ (Fin.castSucc b).val ∧
            e a = e (Fin.castSucc b)) := by
          intro h
          have := b.isLt
          rw [Fin.val_castSucc] at h
          omega
        simp only [hcs, ite_false, Finset.sum_const_zero, zero_add, Fin.val_last, le_refl,
          true_and]
      simp only [hinner]
      rw [Fin.sum_univ_castSucc, Finset.card_filter, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, true_and, Fin.val_last, lt_self_iff_false,
        false_and, ite_false, add_zero, ite_true, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : e (Fin.castSucc a) = e (Fin.last k)
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · have h1 (z : ℂ) : ¬ ∃ l : Fin n, r ≤ l.val ∧ e l = z := by
      rintro ⟨l, hl, _⟩
      have := l.isLt
      omega
    have h2 (kl : Fin n × Fin n) : ¬ (kl.1.val < r ∧ r ≤ kl.2.val ∧ e kl.1 = e kl.2) := by
      intro h
      have := kl.2.isLt
      omega
    simp only [h1, h2, ite_false, Finset.sum_const_zero]

theorem normSq_circlePoint (x : ℝ) : Complex.normSq (circlePoint x) = 1 := by
  rw [Complex.normSq_eq_norm_sq, circlePoint, Complex.norm_exp_ofReal_mul_I, one_pow]

end DiagonalSignature

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "U" => normOneUnitary σ
local notation "p" => harrisSignature n C.distinguished

variable {μ : Measure ↥(normOne D.rationalInvolution)} {γ : (D.rationalInvolution.Points ℝ)}
  {c c' : ℝ}

/-- The orbital measures at `γ` with centralizer measure multiplied by `b` and quotient
measure divided by `b`; the trace-density scale is multiplied by `b`. -/
def OrbitalMeasures.scaleDensity (M : OrbitalMeasures D C μ γ c)
    (b : ℝ≥0) (hb : b ≠ 0) (hc' : (b : ℝ) * c = c') : OrbitalMeasures D C μ γ c' := by
  let : IsHaarMeasure M.centralizer := M.haar
  let : IsMulRightInvariant M.centralizer := M.rightInvariant
  exact {
    centralizer := b • M.centralizer
    haar := IsHaarMeasure.nnreal_smul M.centralizer hb
    rightInvariant := inferInstance
    normalizedDensity := hc' ▸ HasTraceDensity.nnreal_smul M.normalizedDensity b
    quotient := b⁻¹ • M.quotient
    compatible := isCompatible_nnreal_smul_subgroup M.compatible b hb }

/-- The compact-form measure multiplied by `b`; the trace-density scale is multiplied by `b`. -/
def CompactFormMeasure.scaleDensity (M : CompactFormMeasure D C γ c)
    (b : ℝ≥0) (hb : b ≠ 0) (hc' : (b : ℝ) * c = c') : CompactFormMeasure D C γ c' := by
  let : IsHaarMeasure M.measure := M.haar
  letI : BorelSpace (compactCentralizer M.point) := ⟨rfl⟩
  exact {
    point := M.point
    spectrum := M.spectrum
    measure := b • M.measure
    haar := IsHaarMeasure.nnreal_smul M.measure hb
    normalizedDensity := hc' ▸ HasTraceDensity.nnreal_smul M.normalizedDensity b
    volume_pos := by
      change 0 < (b • M.measure).real Set.univ
      rw [measureReal_nnreal_smul_apply]
      exact mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)) M.volume_pos }

omit [Module.Finite ℚ A] in
theorem CompactFormMeasure.volume_scaleDensity (M : CompactFormMeasure D C γ c)
    (b : ℝ≥0) (hb : b ≠ 0) (hc' : (b : ℝ) * c = c') :
    ((M.scaleDensity D C b hb hc').measure Set.univ).toReal =
      (b : ℝ) * (M.measure Set.univ).toReal := by
  change (b • M.measure).real Set.univ = (b : ℝ) * M.measure.real Set.univ
  rw [measureReal_nnreal_smul_apply]

/-- The stable class package with every centralizer measure multiplied by `b`, every quotient
measure divided by `b`, and trace-density scale multiplied by `b`. -/
def StableClassMeasures.scaleDensity (M : StableClassMeasures D C μ γ)
    (b : ℝ≥0) (hb : b ≠ 0) : StableClassMeasures D C μ γ where
  densityScale := (b : ℝ) * M.densityScale
  densityScale_pos := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)) M.densityScale_pos
  size := M.size
  representatives := M.representatives
  semisimple := M.semisimple
  inStableClass := M.inStableClass
  distinct := M.distinct
  exhaustive := M.exhaustive
  orbital i := (M.orbital i).scaleDensity D C b hb rfl
  compactForm e := (M.compactForm e).scaleDensity D C b hb rfl

theorem StableClassMeasures.densityScale_scaleDensity (M : StableClassMeasures D C μ γ)
    (b : ℝ≥0) (hb : b ≠ 0) :
    (M.scaleDensity D C b hb).densityScale = (b : ℝ) * M.densityScale := rfl

theorem stableOrbitalIntegral_scaleDensity (M : StableClassMeasures D C μ γ)
    (b : ℝ≥0) (hb : b ≠ 0) (f : G → ℂ) :
    stableOrbitalIntegral D C (M.scaleDensity D C b hb) f =
      (((b⁻¹ : ℝ≥0) : ℝ) : ℂ) * stableOrbitalIntegral D C M f := by
  unfold stableOrbitalIntegral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change centralizerSign D C (M.representatives i) * orbitalIntegral
      (normalized σ (M.representatives i)) (b⁻¹ • (M.orbital i).quotient)
      (orbitalTest D (M.representatives i) f) = _
  rw [DiscreteSeriesSelection.orbitalIntegral_nnreal_smul, mul_left_comm]

/-- Rescaling the trace density does not change the volume-weighted stable orbital integral. -/
theorem weightedStableOrbitalIntegral_scaleDensity (M : StableClassMeasures D C μ γ)
    (b : ℝ≥0) (hb : b ≠ 0) (e : IsElliptic D C γ) (f : G → ℂ) :
    ((((M.scaleDensity D C b hb).compactForm e).measure Set.univ).toReal : ℂ) *
        stableOrbitalIntegral D C (M.scaleDensity D C b hb) f =
      (((M.compactForm e).measure Set.univ).toReal : ℂ) * stableOrbitalIntegral D C M f := by
  rw [stableOrbitalIntegral_scaleDensity]
  change (((((M.compactForm e).scaleDensity D C b hb rfl).measure Set.univ).toReal : ℝ) : ℂ) *
      _ = _
  rw [CompactFormMeasure.volume_scaleDensity, NNReal.coe_inv]
  have hb' : ((b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hb)
  push_cast
  field_simp

/-- For a Haar measure on the norm-one slice, the volume-weighted stable orbital integral
does not depend on the stable class package. -/
theorem weightedStableOrbitalIntegral_eq [IsHaarMeasure μ] (M N : StableClassMeasures D C μ γ)
    (e : IsElliptic D C γ) (f : G → ℂ) :
    (((M.compactForm e).measure Set.univ).toReal : ℂ) * stableOrbitalIntegral D C M f =
      (((N.compactForm e).measure Set.univ).toReal : ℂ) * stableOrbitalIntegral D C N f := by
  let b : ℝ≥0 := ⟨N.densityScale / M.densityScale,
    (div_pos N.densityScale_pos M.densityScale_pos).le⟩
  have hb : b ≠ 0 := by
    intro h
    have h' : N.densityScale / M.densityScale = 0 := congrArg NNReal.toReal h
    exact (div_pos N.densityScale_pos M.densityScale_pos).ne' h'
  have hs : (M.scaleDensity D C b hb).densityScale = N.densityScale := by
    change N.densityScale / M.densityScale * M.densityScale = N.densityScale
    exact div_mul_cancel₀ _ M.densityScale_pos.ne'
  rw [← weightedStableOrbitalIntegral_scaleDensity D C M b hb e f,
    (stableOrbitalValues_eq_of_density_eq D C _ N hs f).2,
    CompactFormMeasure.volume_eq D C (M.scaleDensity D C b hb).densityScale_pos hs
      ((M.scaleDensity D C b hb).compactForm e) (N.compactForm e)]

section Signs

omit [Module.Finite ℚ A] in
theorem pointMatrices_scalarPoint_mul (r : ℝˣ) (g : G) (τ : I) :
    pointMatrices D C (scalarPoint σ r * g) τ = (r : ℝ) • pointMatrices D C g τ := by
  unfold pointMatrices
  change D.realMatrixEquiv C (scalarPoint σ r * g).realElement τ = _
  rw [AlgebraInvolution.Points.realElement_mul]
  change D.realMatrixEquiv C (algebraMap ℝ (ℝ ⊗[ℚ] A) (r : ℝ) * g.realElement) τ = _
  rw [← Algebra.smul_def, map_smul]
  rfl

omit [Module.Finite ℚ A] in
/-- At a Harris point with diagonal matrices whose entries all have absolute value the square
root of the multiplier, Kottwitz's centralizer sign is the compact-form sign times `-1` to the
number of noncompact collisions `(τ, k, l)`, `k < p τ ≤ l`, of equal diagonal entries. -/
theorem centralizerSign_eq_of_pointMatrices_diagonal {γ : G} {e : I → Fin n → ℂ}
    (he : ∀ τ, pointMatrices D C γ τ = Matrix.diagonal (e τ))
    (hn : ∀ τ k, Complex.normSq (e τ k) = (multiplier σ γ : ℝ)) :
    centralizerSign D C γ = compactFormSign D C γ *
      (-1 : ℂ) ^ (Finset.univ.filter fun t : I × Fin n × Fin n =>
        t.2.1.val < p t.1 ∧ p t.1 ≤ t.2.2.val ∧ e t.1 t.2.1 = e t.1 t.2.2).card := by
  unfold centralizerSign
  rw [pow_add]
  change compactFormSign D C γ * (-1 : ℂ) ^ (∑ τ : E →+* ℝ,
    ∑ z ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset,
    if Complex.normSq z = (multiplier σ γ : ℝ) then
      if ∃ x : Fin n → ℂ, pointMatrices D C γ τ *ᵥ x = z • x ∧
        (dotProduct (star x)
          ((signatureMatrix n (if τ = C.distinguished then n - 1 else n)) *ᵥ x)).re < 0
      then (pointMatrices D C γ τ).charpoly.rootMultiplicity z - 1
      else 0
    else 0) = _
  congr 2
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [he τ]
  exact sum_signatureContribution_diagonal (e τ) _ (hn τ) _ (by split_ifs <;> simp)

omit [Module.Finite ℚ A] in
/-- Let `r` be a semisimple Harris point in the stable class of `γ₀` whose normalization is
conjugate in the norm-one group to the torus point with angles `θ`. Then the centralizer sign of
`r` is the compact-form sign of `γ₀` times `(-1) ^ q`, `q` the number of noncompact collisions of
`θ`. -/
theorem centralizerSign_eq_of_isConj_torusPoint {γ₀ r : G} (hr : IsStablyConjugate D γ₀ r)
    (hss : IsSemisimple D C r) (θ : TorusAngles I n)
    (h : IsConj (normalized σ r)
      (((D.harrisNormOneGroupChart C).symm (torusPoint I n p θ) : U) : G₁)) :
    centralizerSign D C r =
      compactFormSign D C γ₀ * (-1 : ℂ) ^ noncompactCollisionCount I n p θ := by
  let ρ : positiveRealScalars := ⟨scale σ r, scale_mem_positiveRealScalars σ r⟩
  let x : G₁ := (((D.harrisNormOneGroupChart C).symm (torusPoint I n p θ) : U) : G₁)
  let y : G := scalarPoint σ ρ.1 * x.val
  have hny : normalized σ y = x := normalized_scalarPoint_mul_normOne σ ρ x
  have hsy : scale σ y = scale σ r := by
    change scale σ (scalarPoint σ ρ.1 * x.val) = _
    rw [scale_mul, scale_scalarPoint, scale_normOne, mul_one]
  have hconj : IsConj r y := isConj_of_isConj_normalized D hsy.symm (by rw [hny]; exact h)
  have hρ : ((ρ.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ρ.1.ne_zero
  rw [centralizerSign_eq_of_isConj D C hss hconj,
    compactFormSign_eq_of_isStablyConjugate D C
      (isStablyConjugate_trans D hr (isStablyConjugate_of_isConj D hconj)),
    centralizerSign_eq_of_pointMatrices_diagonal D C
      (e := fun τ k => ((ρ.1 : ℝ) : ℂ) * circlePoint (θ (τ, k)))]
  · congr 2
    unfold noncompactCollisionCount
    congr 1
    apply Finset.filter_congr
    intro t _
    simp only [mul_right_inj' hρ]
  · intro τ
    change pointMatrices D C (scalarPoint σ ρ.1 *
      (((D.harrisNormOneGroupChart C).symm (torusPoint I n p θ)).val.val)) τ = _
    rw [pointMatrices_scalarPoint_mul, pointMatrices_harrisUnitaryChart_symm]
    have hT : unitaryMatrices I n p (torusPoint I n p θ) τ =
        Matrix.diagonal fun k => circlePoint (θ (τ, k)) := rfl
    rw [hT, ← Matrix.diagonal_smul]
    congr 1
  · intro τ k
    change Complex.normSq _ = ((multiplier σ (scalarPoint σ ρ.1 *
      (((D.harrisNormOneGroupChart C).symm (torusPoint I n p θ)).val.val)) : ℝˣ) : ℝ)
    rw [map_mul (multiplier σ), multiplier_scalarPoint, multiplier_normOneUnitary, mul_one,
      Complex.normSq_mul, Complex.normSq_ofReal, normSq_circlePoint]
    push_cast
    ring

end Signs

end Langlands.Shimura.KottwitzReal
