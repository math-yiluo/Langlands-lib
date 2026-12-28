import Langlands.Endoscopy.LieKernel.SplitMatrixOrbital

/-! # The Fourier transform of a split orbital integral of `GL₂` -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open MeasureTheory QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ENNReal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] locallyOfFiniteType_G2 measurableSpaceF borelSpaceF secondCountableF
  lam_isAddHaarMeasure t2Space_F isModuleTopology_space t2Space_points locallyCompactSpace_points

/-- The upper triangular matrix with diagonal `(p, s)` and corner `r`. -/
abbrev upper (p s r : F) : Space (G2 F) := coord !![p, r; 0, s]

theorem continuous_upper_line (p s : F) : Continuous (fun r : F => upper p s r) := by
  have : (fun r : F => upper p s r) = fun r => e4m (((p, s), r), 0) := rfl
  rw [this]
  exact continuous_e4m.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)

theorem continuous_upper : Continuous (fun t : (F × F) × F => upper t.1.1 t.1.2 t.2) := by
  have : (fun t : (F × F) × F => upper t.1.1 t.1.2 t.2) = fun t => e4m (t, 0) := rfl
  rw [this]
  exact continuous_e4m.comp (continuous_id.prodMk continuous_const)

theorem continuous_entry (i j : Fin 2) :
    Continuous (fun y : Space (G2 F) => (coord (F := F)).symm y i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_coord_symm)

/-- The integrand of the split Fourier formula. -/
def phiFun (ψ : UnitaryAdditiveCharacter F) (a b : F) (φ : Space (G2 F) → ℂ)
    (q : ((F × F) × F) × rationalPoints (G2 F)) : ℂ :=
  ψ.complex (a * q.1.1.1 + b * q.1.1.2) * φ (q.2⁻¹ • upper q.1.1.1 q.1.1.2 q.1.2)

theorem integrable_line (dg : Measure (rationalPoints (G2 F))) [IsFiniteMeasureOnCompacts dg]
    [SFinite dg] (ψ : UnitaryAdditiveCharacter F) (p s c : F) (hc : c ≠ 0)
    (φ : Space (G2 F) → ℂ) (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    Integrable (fun q : F × rationalPoints (G2 F) => φ (q.2⁻¹ • upper p s (c * q.1)))
      ((lam ψ).prod (dg.restrict (kSub (F := F) : Set (rationalPoints (G2 F))))) :=
  integrable_conj (lam ψ) dg (fun r => upper p s (c * r))
    ((continuous_upper_line p s).comp (continuous_const.mul continuous_id))
    (fun y => (coord (F := F)).symm y 0 1 / c) ((continuous_entry 0 1).div_const c)
    (fun r => by simp [upper, hc]) φ hφ hφs

theorem integrable_phiFun (dg : Measure (rationalPoints (G2 F))) [IsFiniteMeasureOnCompacts dg]
    [SFinite dg] (ψ : UnitaryAdditiveCharacter F) (a b : F)
    (φ : Space (G2 F) → ℂ) (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    Integrable (phiFun ψ a b φ)
      ((((lam ψ).prod (lam ψ)).prod (lam ψ)).prod
        (dg.restrict (kSub (F := F) : Set (rationalPoints (G2 F))))) := by
  have hcπ : Continuous (fun y : Space (G2 F) =>
      (((coord (F := F)).symm y 0 0, (coord (F := F)).symm y 1 1), (coord (F := F)).symm y 0 1)) :=
    ((continuous_entry 0 0).prodMk (continuous_entry 1 1)).prodMk (continuous_entry 0 1)
  have h0 := integrable_conj (((lam ψ).prod (lam ψ)).prod (lam ψ)) dg
    (fun t => upper t.1.1 t.1.2 t.2) continuous_upper _ hcπ
    (fun t => by simp [upper]) φ hφ hφs
  have hψ : Continuous (fun q : ((F × F) × F) × rationalPoints (G2 F) =>
      ψ.complex (a * q.1.1.1 + b * q.1.1.2)) :=
    ψ.continuous_complex.comp
      ((continuous_const.mul (continuous_fst.comp (continuous_fst.comp continuous_fst))).add
        (continuous_const.mul (continuous_snd.comp (continuous_fst.comp continuous_fst))))
  refine h0.bdd_mul (c := 1) hψ.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [ψ.norm_complex]

/-- The unipotent-compact integral at a regular diagonal point. -/
theorem nk_diag (ψ : UnitaryAdditiveCharacter F) (dg : Measure (rationalPoints (G2 F)))
    [IsFiniteMeasureOnCompacts dg] [SFinite dg] {p s : F} (hps : p ≠ s)
    (φ : Space (G2 F) → ℂ) (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    nkIntegral ψ dg φ (coord (Matrix.diagonal ![p, s])) =
      ((LocalField.residueNormalizedAbsoluteValue F (p - s))⁻¹ : ℝ) *
        ∫ r, ∫ k, φ (k⁻¹ • upper p s r)
          ∂(dg.restrict (kSub (F := F) : Set (rationalPoints (G2 F)))) ∂lam ψ := by
  have hc : p - s ≠ 0 := sub_ne_zero.mpr hps
  unfold nkIntegral
  have h1 : ∀ q : F × rationalPoints (G2 F),
      φ (q.2⁻¹ • ((nHomeo q.1).val⁻¹ • coord (Matrix.diagonal ![p, s]))) =
        φ (q.2⁻¹ • upper p s ((p - s) * q.1)) := by
    intro q
    rw [nHomeo_inv_smul, unip_conj_diag]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1),
    integral_prod _ (integrable_line dg ψ p s (p - s) hc φ hφ hφs)]
  exact integral_comp_mul_left ψ
    (fun r => ∫ k, φ (k⁻¹ • upper p s r)
      ∂(dg.restrict (kSub (F := F) : Set (rationalPoints (G2 F))))) hc

/-- Coherent torus measures give one measure on the diagonal torus. -/
theorem exists_torusMeasure {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)
    (hcoh : CoherentMeasures (G2 F) P.dg P.measures) :
    ∃ dt : Measure (tSub (F := F)), ∀ x (hx : Regular (G2 F) x), torus (G2 F) x = tSub →
      (P.measures x hx).dh.map Subtype.val = dt.map Subtype.val := by
  have hX : Regular (G2 F) (coord (F := F) (Matrix.diagonal ![0, 1])) := regular_diag zero_ne_one
  refine ⟨(P.measures _ hX).dh, fun x hx htx => ?_⟩
  have hs : SendsTorus (G2 F) x (coord (F := F) (Matrix.diagonal ![0, 1])) 1 := by
    intro t
    rw [one_mul, inv_one, mul_one, htx]
    rfl
  have h := hcoh x _ hx hX 1 hs
  have hf : (fun t : torus (G2 F) x => (1 : rationalPoints (G2 F)) * t.val * 1⁻¹) =
      Subtype.val := by
    funext t
    rw [one_mul, inv_one, mul_one]
  rw [hf] at h
  exact h

section Formula

variable {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ) (dt : Measure (tSub (F := F)))
  (hdt : ∀ x (hx : Regular (G2 F) x), torus (G2 F) x = tSub →
    (P.measures x hx).dh.map Subtype.val = dt.map Subtype.val)
include hdt

/-- The normalized orbital integral at a regular diagonal point. -/
theorem J_diag {p s : F} (hps : p ≠ s) (φ : SchwartzBruhat (Space (G2 F))) :
    P.J (coord (Matrix.diagonal ![p, s])) φ = iwasawaConst ψ dt *
      ∫ r, ∫ k, φ.val (k⁻¹ • upper p s r)
        ∂(P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F)))) ∂lam ψ := by
  have := P.dg.2
  have hx := regular_diag (F := F) hps
  have htx := torus_diag_eq (F := F) hps
  unfold Kernel.J
  rw [dif_pos hx, orbitalIntegral_eq_nk P _ hx htx dt (hdt _ hx htx) φ.val φ.2.1.continuous,
    nk_diag ψ P.dg.val hps φ.val φ.2.1.continuous φ.2.2, lieDiscriminantFactor_diag p s hps]
  have hne : ((LocalField.residueNormalizedAbsoluteValue F (p - s) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (LocalField.residueNormalizedAbsoluteValue F).ne_zero (sub_ne_zero.mpr hps)
  rw [Complex.ofReal_inv, mul_left_comm, mul_inv_cancel_left₀ hne]

/-- The left side of the split Fourier formula. -/
theorem J_hat_diag [CharZero F]
    (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y))
    {a b : F} (hab : a ≠ b) (f : SchwartzBruhat (Space (G2 F))) :
    P.J (coord (Matrix.diagonal ![a, b])) (P.hat f) = iwasawaConst ψ dt *
      ∫ k, ∫ t : (F × F) × F, phiFun ψ a b f.val (t, k)
        ∂(((lam ψ).prod (lam ψ)).prod (lam ψ))
        ∂(P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F)))) := by
  have := P.dg.2
  rw [J_diag P dt hdt hab (P.hat f)]
  congr 1
  have hint := integrable_conj (lam ψ) P.dg.val (fun r => upper a b r) (continuous_upper_line a b)
    (fun y => (coord (F := F)).symm y 0 1) (continuous_entry 0 1) (fun r => by simp [upper])
    (P.hat f).val (P.hat f).2.1.continuous (P.hat f).2.2
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  obtain ⟨h, hh1, hh2⟩ := ((fourier.2 (G2 F) ψ P).2.2.2.2.1 k).2 f
  have e1 : ∀ r, (P.hat f).val (k⁻¹ • upper a b r) = (P.hat h).val (upper a b r) :=
    fun r => (hh2 _).symm
  simp only
  rw [integral_congr_ae (Filter.Eventually.of_forall e1), integral_hat_line P ht h a b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  unfold phiFun
  rw [hh1]

omit hdt in
/-- The diagonal of `F × F` is null. -/
theorem ae_ne_diag (ψ : UnitaryAdditiveCharacter F) :
    ∀ᵐ t ∂((lam ψ).prod (lam ψ)), t.1 ≠ t.2 := by
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  have := IsModuleTopology.isTopologicalAddGroup F F
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have hm : MeasurableSet {t : F × F | t.1 = t.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hm]
  have : ∀ x : F, (lam ψ) (Prod.mk x ⁻¹' {t : F × F | t.1 = t.2}) = 0 := by
    intro x
    have hs : Prod.mk x ⁻¹' {t : F × F | t.1 = t.2} = {x} := by
      ext y
      simp [eq_comm]
    rw [hs, measure_singleton]
  simp [this]

/-- The right side of the split Fourier formula. -/
theorem integral_J_diag (a b : F) (f : SchwartzBruhat (Space (G2 F))) :
    ∫ t : F × F, ψ.complex (a * t.1 + b * t.2) * P.J (coord (Matrix.diagonal ![t.1, t.2])) f
        ∂((lam ψ).prod (lam ψ)) =
      iwasawaConst ψ dt * ∫ t : (F × F) × F, ∫ k, phiFun ψ a b f.val (t, k)
        ∂(P.dg.val.restrict (kSub (F := F) : Set (rationalPoints (G2 F))))
        ∂(((lam ψ).prod (lam ψ)).prod (lam ψ)) := by
  have := P.dg.2
  have hΦ := integrable_phiFun P.dg.val ψ a b f.val f.2.1.continuous f.2.2
  rw [integral_congr_ae ((ae_ne_diag ψ).mono fun t ht => by rw [J_diag P dt hdt ht f]),
    integral_prod _ hΦ.integral_prod_left, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [phiFun, integral_const_mul]
  ring

/-- The Fourier transform of a regular split orbital integral of `GL₂`. -/
theorem J_hat_split [CharZero F]
    (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y))
    {a b : F} (hab : a ≠ b) (f : SchwartzBruhat (Space (G2 F))) :
    P.J (coord (Matrix.diagonal ![a, b])) (P.hat f) =
      ∫ t : F × F, ψ.complex (a * t.1 + b * t.2) * P.J (coord (Matrix.diagonal ![t.1, t.2])) f
        ∂((lam ψ).prod (lam ψ)) := by
  have := P.dg.2
  have hΦ := integrable_phiFun P.dg.val ψ a b f.val f.2.1.continuous f.2.2
  rw [J_hat_diag P dt hdt ht hab f, integral_J_diag P dt hdt a b f]
  congr 1
  exact (integral_prod_symm _ hΦ).symm.trans (integral_prod _ hΦ)

end Formula

end Langlands.Endoscopy.LieKernel.SplitMatrix
