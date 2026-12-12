import Langlands.Shimura.Unitary.HarrisBallHaar
import Langlands.Shimura.Unitary.HarrisEllipticOrbitalBall
import Langlands.Shimura.Unitary.HarrisEllipticWeylImageBound
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Langlands.Shimura.Unitary.HarrisWeylEigenvalueGaps
import Batteries.Tactic.OpenPrivate

/-! # Weighted Haar integrability on the Harris elliptic conjugacy image -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix.Norms.Operator ComplexConjugate

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.BaseChange Langlands.GeneralLinear Langlands.JacquetLanglands
open private compactPhasePairs from Langlands.Shimura.Unitary.HarrisEllipticWeightedOrbitalKernel
open private secondCountableTopology_harrisBallGroup from Langlands.Shimura.Unitary.HarrisBallTrivialization
open private isOpen_harrisEllipticRegularParameters from Langlands.Shimura.Unitary.HarrisEllipticWeylImageBound

variable {I : Type} [Fintype I] [DecidableEq I] {d : I}

section Weights

variable {r : ℕ}
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "H" => harrisRankOneSquaredHeight
local notation "D" => harrisUnitaryAbsoluteDiscriminant

private theorem harrisRankOneSquaredHeight_eq_trace (a : A) :
    H a = (Matrix.trace (a * star a)).re := by
  simp [harrisRankOneSquaredHeight, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.star_apply, Complex.mul_conj', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]

private theorem harrisRankOneSquaredHeight_unitPhase {z : ℂ} (hz : ‖z‖ = 1) (a : A) :
    H (z • a) = H a := by
  have hz' : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  simp [harrisRankOneSquaredHeight, Matrix.smul_apply, Complex.normSq_mul, hz']

/-- The nonnegative height factor of the weighted Haar integral. -/
def harrisUnitaryHeightWeight (s : ℝ) (g : G) : ℝ≥0∞ :=
  ENNReal.ofReal (H (harrisUnitaryComponent d g) ^ s)

omit [Fintype I] in
/-- The height factor is invariant under conjugation by the compact subgroup. -/
theorem harrisUnitaryHeightWeight_compact_conj (s : ℝ) (k : K) (g : G) :
    harrisUnitaryHeightWeight s ((k : G)⁻¹ * g * (k : G)) = harrisUnitaryHeightWeight s g := by
  let u := harrisUnitaryComponentUnit (k : G) d
  let a := harrisUnitaryComponent d g
  have hu : (u : A) * star (u : A) = 1 := (mem_harrisUnitaryCompact_iff k.val).mp k.2 d
  have hu' : (↑u⁻¹ : A) = star (u : A) := Units.inv_eq_of_mul_eq_one_right hu
  have hstar : star (↑u⁻¹ : A) = (u : A) := by rw [hu', star_star]
  change ENNReal.ofReal (H ((↑u⁻¹ : A) * a * (u : A)) ^ s) = ENNReal.ofReal (H a ^ s)
  apply congrArg (fun x : ℝ => ENNReal.ofReal (x ^ s))
  rw [harrisRankOneSquaredHeight_eq_trace, harrisRankOneSquaredHeight_eq_trace]
  apply congrArg Complex.re
  rw [star_mul, star_mul, hstar]
  calc
    _ = Matrix.trace ((↑u⁻¹ : A) * (a * ((u : A) * star (u : A)) * star a) * (u : A)) := by
      simp only [mul_assoc]
    _ = Matrix.trace (a * star a) := by
      rw [hu, mul_one, Matrix.trace_mul_cycle, u.mul_inv, one_mul]

/-- The absolute Weyl discriminant is invariant under conjugation. -/
theorem harrisUnitaryAbsoluteDiscriminant_conj (g t : G) : D (g⁻¹ * t * g) = D t := by
  unfold harrisUnitaryAbsoluteDiscriminant
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [harrisUnitaryComponentUnit_mul, harrisUnitaryComponentUnit_mul, harrisUnitaryComponentUnit_inv]
  simpa only [inv_inv] using congrArg norm
    (weylDiscriminant_conj (harrisUnitaryComponentUnit g j)⁻¹ (harrisUnitaryComponentUnit t j))

/-- The Weyl discriminant is positive on the placewise regular locus. -/
theorem harrisUnitaryAbsoluteDiscriminant_pos {t : G} (ht : t ∈ harrisUnitaryRegularSet (r + 1) I d) :
    0 < D t := by
  refine Finset.prod_pos fun j _ => norm_pos_iff.mpr ?_
  exact (complexWeylDiscriminantRegularity _ _).mpr (Polynomial.nodup_roots (ht j))

theorem continuous_harrisUnitaryAbsoluteDiscriminant : Continuous (D : G → ℝ) :=
  continuous_finsetProd _ fun j _ =>
    (continuous_weylDiscriminant.comp (continuous_harrisUnitaryComponentUnit j)).norm

/-- The height power divided by the square root of the absolute Weyl discriminant. -/
def harrisUnitaryWeylWeight (s : ℝ) (g : G) : ℝ≥0∞ :=
  harrisUnitaryHeightWeight s g / ENNReal.ofReal (Real.sqrt (D g))

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]

omit [Fintype I] in
theorem measurable_harrisUnitaryHeightWeight (s : ℝ) :
    Measurable (harrisUnitaryHeightWeight s : G → ℝ≥0∞) := by
  have h : Continuous (fun g : G => H (harrisUnitaryComponent d g)) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have he : Continuous (fun a : A => a i j) := continuous_id.matrix_elem i j
    exact Complex.continuous_normSq.comp (he.comp (continuous_harrisUnitaryComponent d))
  have hr : ContinuousOn (fun x : ℝ => x ^ s) ({0} : Set ℝ)ᶜ := by
    intro x hx
    exact (Real.continuousAt_rpow_const x s (Or.inl hx)).continuousWithinAt
  exact ((hr.measurable_of_countable_compl (by simp)).comp h.measurable).ennreal_ofReal

theorem measurable_harrisUnitaryWeylWeight (s : ℝ) :
    Measurable (harrisUnitaryWeylWeight s : G → ℝ≥0∞) :=
  (measurable_harrisUnitaryHeightWeight s).div
    (Real.continuous_sqrt.comp continuous_harrisUnitaryAbsoluteDiscriminant).measurable.ennreal_ofReal

omit [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)] in
/-- On regular Cartan parameters the Weyl Jacobian cancels the reciprocal square root. -/
theorem harrisUnitaryWeylWeight_mul_discriminant (s : ℝ) (g t : G)
    (ht : t ∈ harrisUnitaryRegularSet (r + 1) I d) :
    ENNReal.ofReal (D t) * harrisUnitaryWeylWeight s (g⁻¹ * t * g) =
      ENNReal.ofReal (Real.sqrt (D t)) * harrisUnitaryHeightWeight s (g⁻¹ * t * g) := by
  have hd := harrisUnitaryAbsoluteDiscriminant_pos ht
  rw [harrisUnitaryWeylWeight, harrisUnitaryAbsoluteDiscriminant_conj, div_eq_mul_inv]
  let c := Real.sqrt (D t)
  let b := ENNReal.ofReal c
  have hc : 0 < c := Real.sqrt_pos.2 hd
  have hD : ENNReal.ofReal (D t) = b * b := by
    rw [← ENNReal.ofReal_mul hc.le, ← pow_two, Real.sq_sqrt hd.le]
  rw [hD]
  calc
    _ = (b * harrisUnitaryHeightWeight s (g⁻¹ * t * g)) * b * b⁻¹ := by ac_rfl
    _ = _ := ENNReal.mul_inv_cancel_right (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top

end Weights

section EllipticOrbitalBound

variable {m : ℕ}
local notation "r" => (m + 1)
local notation "n" => (m + 2)
local notation "G" => HarrisUnitaryGroup n I d
local notation "K" => harrisUnitaryCompact n I d
local notation "A" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => (I → Fin n → ℝ)
local notation "B" => HarrisNegativeBall r
local notation "σ" => (harrisBallSection I d : B → G)
local notation "τ" => harrisEllipticCartan n I d
local notation "D" => harrisUnitaryAbsoluteDiscriminant
local notation "H" => harrisRankOneSquaredHeight
local notation "c" => (Fin.last r)

private def phaseValue (a : E) (j : I) (i : Fin n) : ℂ := Complex.exp ((a j i : ℂ) * Complex.I)

omit [Fintype I] [DecidableEq I] in
private theorem norm_phaseValue (a : E) (j : I) (i : Fin n) : ‖phaseValue a j i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem ellipticComponent_gap (a : E) (j : I) :
    Real.sqrt ‖weylDiscriminant (harrisUnitaryComponentUnit (τ a) j)‖ =
      harrisCompactPhaseGapProduct (phaseValue a j) := by
  let z (i : Fin n) : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero ((a j i : ℂ) * Complex.I))
  have he : harrisUnitaryComponentUnit (τ a) j = Iwasawa.diagonalUnits z := by
    apply Units.ext
    rw [Iwasawa.diagonalUnits_val]
    exact harrisEllipticCartan_matrix a j
  rw [he]
  exact harrisDiagonalWeylEigenvalueGaps n z (Finset.prod_eq_one fun i _ => norm_phaseValue a j i)

private theorem gapProduct_unitPhase (z : ℂ) (hz : ‖z‖ = 1) (u : Fin n → ℂ) :
    harrisCompactPhaseGapProduct (fun i => z * u i) = harrisCompactPhaseGapProduct u := by
  unfold harrisCompactPhaseGapProduct
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← mul_sub, norm_mul, hz, one_mul]

omit [Fintype I] [DecidableEq I] in
private theorem gapProduct_bounded (a : E) (j : I) :
    harrisCompactPhaseGapProduct (phaseValue a j) ≤ (2 : ℝ) ^ (compactPhasePairs n).card := by
  unfold harrisCompactPhaseGapProduct
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
  simpa [norm_phaseValue, one_add_one_eq_two] using norm_sub_le (phaseValue a j p.1) (phaseValue a j p.2)

private theorem elliptic_normalize (a : E) :
    ∃ u : Fin r → ℂ, (∀ i, ‖u i‖ = 1) ∧
      harrisCompactPhaseGapProduct (phaseValue a d) =
        (∏ i, ‖1 - u i‖) * harrisCompactPhaseGapProduct u ∧
      ∀ b : B, H (harrisUnitaryComponent d ((σ b)⁻¹ * τ a * σ b)) =
        H (harrisEllipticBallConjugate u b.val) := by
  let z := phaseValue a d c
  let u (i : Fin r) := phaseValue a d i.castSucc / z
  have hz : ‖z‖ = 1 := norm_phaseValue a d c
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hu (i : Fin r) : ‖u i‖ = 1 := by simp [u, hz, norm_phaseValue]
  have hphase : phaseValue a d = fun i => z * Fin.snoc (α := fun _ => ℂ) u 1 i := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [z]
    · simp [u, div_eq_mul_inv, mul_comm z _, hz₀]
  refine ⟨u, hu, ?_, fun b => ?_⟩
  · rw [hphase, gapProduct_unitPhase z hz, harrisPhaseGapProduct_snoc, mul_comm]
    simp only [norm_sub_rev (1 : ℂ)]
  · have hb : harrisUnitaryComponent d (σ b) = ballReflection b.val := by
      change harrisUnitaryMatrix (σ b) d = _
      rw [harrisUnitaryMatrix_harrisBallSection, harrisBallSectionMatrices_self]
    have ha : harrisUnitaryComponent d (τ a) = z • Matrix.diagonal (Fin.snoc u 1) := by
      change harrisUnitaryMatrix (τ a) d = _
      rw [harrisEllipticCartan_matrix]
      change Matrix.diagonal (phaseValue a d) = _
      rw [hphase, ← Matrix.diagonal_smul]
      rfl
    rw [harrisBallSection_inv, map_mul, map_mul, hb, ha, Matrix.mul_smul, Matrix.smul_mul,
      harrisRankOneSquaredHeight_unitPhase hz]
    rfl

variable [MeasurableSpace (HarrisUnitaryGroup (m + 2) I d)]
  [BorelSpace (HarrisUnitaryGroup (m + 2) I d)]

/-- For elliptic Cartan parameters, the square root of the Weyl discriminant
normalizes the height integral on the conjugators uniformly. -/
theorem exists_harrisEllipticOrbitalBound (μ : Measure G) [μ.IsHaarMeasure] (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ a : E, τ a ∈ harrisUnitaryRegularSet n I d →
      ENNReal.ofReal (Real.sqrt (D (τ a))) *
        (∫⁻ g, harrisUnitaryHeightWeight (-(((m : ℝ) + 1 + η) / 2)) (g⁻¹ * τ a * g) ∂μ) ≤ C := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : CompactSpace K := compactSpace_harrisUnitaryCompact n I d
  let ν : Measure K := Measure.haar
  obtain ⟨α, _, hα⟩ := exists_harrisBallHaar_lintegral μ ν
  obtain ⟨L, _, hL⟩ := harrisEllipticOrbitalBall m η hη
  let N := (2 : ℝ) ^ ((compactPhasePairs n).card * (Finset.univ.erase d).card)
  have hν : ν univ < ∞ := isCompact_univ.measure_lt_top
  refine ⟨((α : ℝ≥0∞) * ν univ * ENNReal.ofReal N) * ENNReal.ofReal L,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hν)
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top, fun a ha => ?_⟩
  let t := τ a
  let p := -(((m : ℝ) + 1 + η) / 2)
  obtain ⟨u, hu, hgap, hball⟩ := elliptic_normalize a
  let q := (∏ i, ‖1 - u i‖) * harrisCompactPhaseGapProduct u
  have hq : Real.sqrt ‖weylDiscriminant (harrisUnitaryComponentUnit t d)‖ = q :=
    (ellipticComponent_gap a d).trans hgap
  have hqpos : 0 < q := by
    rw [← hq]
    exact Real.sqrt_pos.2 (norm_pos_iff.mpr
      ((complexWeylDiscriminantRegularity _ _).mpr (Polynomial.nodup_roots (ha d))))
  have huneq (i : Fin r) : u i ≠ 1 := by
    intro hi
    have hz : (∏ j, ‖1 - u j‖) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [q, hz] at hqpos
  have hD : Real.sqrt (D t) ≤ q * N := by
    unfold harrisUnitaryAbsoluteDiscriminant
    rw [Real.sqrt_prod _ (fun j _ => norm_nonneg _), ← Finset.mul_prod_erase _ _ (Finset.mem_univ d), hq]
    apply mul_le_mul_of_nonneg_left _ hqpos.le
    calc
      _ = ∏ j ∈ Finset.univ.erase d, harrisCompactPhaseGapProduct (phaseValue a j) :=
        Finset.prod_congr rfl fun j _ => ellipticComponent_gap a j
      _ ≤ ∏ _j ∈ Finset.univ.erase d, (2 : ℝ) ^ (compactPhasePairs n).card :=
        Finset.prod_le_prod₀ (fun j _ => by unfold harrisCompactPhaseGapProduct; positivity)
          (fun j _ => gapProduct_bounded a j)
      _ = N := by simp [N, pow_mul]
  let F (z : Fin r → ℂ) := ENNReal.ofReal (H (harrisEllipticBallConjugate u z) ^ p)
  let f (g : G) := harrisUnitaryHeightWeight p (g⁻¹ * t * g)
  have hf : Measurable f := (measurable_harrisUnitaryHeightWeight p).comp
    ((continuous_id.inv.mul continuous_const).mul continuous_id).measurable
  have hmeasure : (∫⁻ b : B, F b.val ∂ballMeasureOnSubtype r) = ∫⁻ b, F b ∂ballMeasure r := by
    rw [ballMeasureOnSubtype, lintegral_subtype_comap measurableSet_harrisNegativeBallSet,
      Measure.restrict_eq_self_of_ae_mem ae_mem_harrisNegativeBallSet]
  have hFb : Measurable (fun b : B => F b.val) := by
    have he : (fun b : B => F b.val) = f ∘ σ := by
      funext b
      exact congrArg (fun x : ℝ => ENNReal.ofReal (x ^ p)) (hball b).symm
    rw [he]
    exact hf.comp continuous_harrisBallSection.measurable
  have hdis : ∫⁻ g, f g ∂μ = (α : ℝ≥0∞) * (ν univ * ∫⁻ b, F b ∂ballMeasure r) := by
    rw [hα f hf]
    change (α : ℝ≥0∞) * (∫⁻ b, ∫⁻ k, f (σ b * (k : G)) ∂ν ∂ballMeasureOnSubtype r) = _
    have hkb (b : B) : ∫⁻ k, f (σ b * (k : G)) ∂ν = ν univ * F b.val := by
      have he : (fun k : K => f (σ b * (k : G))) = fun _ => F b.val := by
        funext k
        change harrisUnitaryHeightWeight p (((σ b * (k : G))⁻¹ * t * (σ b * (k : G)))) = _
        rw [show (σ b * (k : G))⁻¹ * t * (σ b * (k : G)) =
          (k : G)⁻¹ * ((σ b)⁻¹ * t * σ b) * (k : G) by group,
          harrisUnitaryHeightWeight_compact_conj]
        exact congrArg (fun x : ℝ => ENNReal.ofReal (x ^ p)) (hball b)
      rw [he, lintegral_const, mul_comm]
    simp_rw [hkb]
    rw [lintegral_const_mul _ hFb, hmeasure]
  change ENNReal.ofReal (Real.sqrt (D t)) * (∫⁻ g, f g ∂μ) ≤ _
  rw [hdis]
  calc
    _ ≤ ENNReal.ofReal (q * N) * ((α : ℝ≥0∞) * (ν univ * ∫⁻ b, F b ∂ballMeasure r)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hD) le_rfl
    _ = ((α : ℝ≥0∞) * ν univ * ENNReal.ofReal N) *
        (ENNReal.ofReal q * ∫⁻ b, F b ∂ballMeasure r) := by
      rw [ENNReal.ofReal_mul hqpos.le]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (hL u hu huneq)

/-- On the regular elliptic conjugacy image, the height power divided by the
square root of the Weyl discriminant has finite Haar integral. -/
def HarrisEllipticWeylIntegrabilityStatement : Prop :=
  have := ‹BorelSpace (HarrisUnitaryGroup (m + 2) I d)›;
  ∀ (μ : Measure G), μ.IsHaarMeasure → ∀ η : ℝ, 0 < η →
    (∫⁻ y in harrisEllipticRegularImage r I d,
      harrisUnitaryWeylWeight (-(((m : ℝ) + 1 + η) / 2)) y ∂μ) < ∞

theorem harrisEllipticWeylIntegrability :
    HarrisEllipticWeylIntegrabilityStatement (m := m) (I := I) (d := d) := by
  intro μ hμ η hη
  let : μ.IsHaarMeasure := hμ
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let P := harrisEllipticRegularParameters r I d
  let p := -(((m : ℝ) + 1 + η) / 2)
  let f : G → ℝ≥0∞ := harrisUnitaryWeylWeight p
  let W (x : G × E) := ENNReal.ofReal (D (τ x.2)) * f (x.1⁻¹ * τ x.2 * x.1)
  have hf : Measurable f := measurable_harrisUnitaryWeylWeight p
  have hτ : Continuous (τ : E → G) := continuous_harrisEllipticCartan
  have hW : Measurable W :=
    (continuous_harrisUnitaryAbsoluteDiscriminant.comp (hτ.comp continuous_snd)).measurable.ennreal_ofReal.mul
      (hf.comp ((continuous_fst.inv.mul (hτ.comp continuous_snd)).mul continuous_fst).measurable)
  obtain ⟨C, hC₀, hC⟩ := exists_harrisEllipticOrbitalBound μ η hη
  let Q : Set E := pi univ (fun _ => pi univ (fun _ => Icc (-(2 * Real.pi)) (2 * Real.pi)))
  have hQP : P ⊆ Q := by
    intro a ha
    simp only [Q, mem_pi, mem_univ, forall_const]
    exact fun j i => Ioo_subset_Icc_self (ha.1 j i)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hP : (volume : Measure E) P < ∞ := (measure_mono hQP).trans_lt hQ.measure_lt_top
  have hmP : MeasurableSet P := isOpen_harrisEllipticRegularParameters.measurableSet
  have hWfin : (∫⁻ x in univ ×ˢ P, W x ∂μ.prod volume) < ∞ := by
    rw [setLIntegral_prod_symm W hW.aemeasurable]
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC₀ hP)
    rw [← Measure.restrict_apply_univ, ← lintegral_const C]
    refine setLIntegral_mono' hmP fun a ha => ?_
    rw [Measure.restrict_univ]
    have hW' (g : G) : W (g, a) =
        ENNReal.ofReal (Real.sqrt (D (τ a))) * harrisUnitaryHeightWeight p (g⁻¹ * τ a * g) :=
      harrisUnitaryWeylWeight_mul_discriminant p g (τ a) ha.2
    simp_rw [hW']
    have hg : Measurable (fun g : G => harrisUnitaryHeightWeight p (g⁻¹ * τ a * g)) :=
      (measurable_harrisUnitaryHeightWeight p).comp
        ((continuous_id.inv.mul continuous_const).mul continuous_id).measurable
    rw [lintegral_const_mul _ hg]
    exact hC a ha.2
  have hb : (0 : ℝ≥0∞) < (volume : Measure E) (harrisCartanAngleBox n I) :=
    harrisCartanAngleBox_volume_pos
  have hi := harrisEllipticWeylImageBound μ hμ f hf
  have hprod := hi.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hWfin)
  exact (ENNReal.mul_lt_top_iff.mp hprod).elim And.left (fun h => h.elim
    (fun h₀ => h₀.symm ▸ ENNReal.zero_lt_top) (fun hb₀ => (hb.ne' hb₀).elim))

end EllipticOrbitalBound

end Langlands.Shimura
