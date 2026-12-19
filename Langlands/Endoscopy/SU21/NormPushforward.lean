import Langlands.Endoscopy.SU21.NormSign
import Langlands.ClassFieldTheory.Local.NormOrderProof
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.Representation.Whittaker.JPSDilationAssemblyProof
import Langlands.LocalFactor.Abelian.Definitions

/-! # Pushforward of Haar measure along the norm of a quadratic extension -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis Langlands.LocalClassField
open scoped NNReal ENNReal Topology

namespace Langlands.Endoscopy.SU21.NormInduction

universe u v

/-- The norm of a finite extension carrying its module topology is continuous. -/
theorem continuous_algebraNorm {K L : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [Field L] [Algebra K L] [FiniteDimensional K L] [TopologicalSpace L]
    [IsModuleTopology K L] : Continuous (Algebra.norm K : L → K) := by
  let b := Module.finBasis K L
  have hf : Continuous (Algebra.leftMulMatrix b).toLinearMap :=
    IsModuleTopology.continuous_of_linearMap _
  have h : (Algebra.norm K : L → K) = fun x => (Algebra.leftMulMatrix b x).det := by
    funext x
    exact Algebra.norm_eq_matrix_det b x
  rw [h]
  exact hf.matrix_det

/-- An extended quasicharacter is Borel measurable. -/
theorem measurable_characterExtension {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (T : F.TopologicalData) :
    letI := T.topology
    letI := borel F.Carrier
    ∀ χ : Quasicharacter F.Carrier,
      Measurable (LocalFactor.PadicAbelian.characterExtension T χ) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  intro χ
  classical
  have hc : ContinuousOn (LocalFactor.PadicAbelian.characterExtension T χ) {x | x ≠ 0} :=
    Quasicharacter.continuousOn_extendZero χ
  have hpw : ({x : F.Carrier | x ≠ 0}.piecewise
      (LocalFactor.PadicAbelian.characterExtension T χ) 0) =
      LocalFactor.PadicAbelian.characterExtension T χ := by
    funext x
    by_cases hx : x = 0
    · subst hx
      simp [LocalFactor.PadicAbelian.characterExtension]
    · simp [Set.piecewise, hx]
  rw [← hpw]
  exact hc.measurable_piecewise continuousOn_const
    (measurableSet_singleton (0 : F.Carrier)).compl

section Pushforward

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

omit [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [Algebra.IsQuadraticExtension F.Carrier E.Carrier] in
/-- For a nontrivial sign `η` with kernel the norm subgroup, the extension of `η`
by zero takes the value `1` exactly at the nonzero norms. -/
theorem characterExtension_eq_one_iff (TF : F.TopologicalData)
    [FiniteDimensional F.Carrier E.Carrier] :
    letI := TF.topology
    ∀ (η : Quasicharacter F.Carrier), IsNormSign E.Carrier η → ∀ y : F.Carrier,
      LocalFactor.PadicAbelian.characterExtension TF η y = 1 ↔
        ∃ h : y ≠ 0, Units.mk0 y h ∈ normSubgroup F.Carrier E.Carrier := by
  let := TF.topology
  intro η hη y
  classical
  by_cases hy : y = 0
  · subst hy
    simp [LocalFactor.PadicAbelian.characterExtension]
  · simp only [LocalFactor.PadicAbelian.characterExtension, hy, dite_false, ne_eq,
      not_false_eq_true, exists_true_left]
    rw [← hη.2.2]
    constructor
    · intro h
      exact Units.ext (by simpa using h)
    · intro h
      rw [h]
      rfl

/-- The values of a sign are `±1`. -/
theorem normSign_eq_neg_one {K : Type*} [Field K] [TopologicalSpace K] (η : Quasicharacter K)
    (hη : ∀ a, (η a) ^ 2 = 1) (a : Kˣ) (ha : η a ≠ 1) : η a = -1 := by
  have h := hη a
  have h' : ((η a : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have ha' : ((η a : ℂˣ) : ℂ) ≠ 1 := fun h1 => ha (Units.ext h1)
  rw [pow_two, mul_self_eq_one_iff] at h'
  exact Units.ext (by simpa using h'.resolve_left ha')

/-- **Pushforward of Haar measure along the norm.** The image of an additive Haar measure
of `E` under `N_{E/F}` is a nonzero multiple of an additive Haar measure of `F` restricted to
the set of nonzero norms, that is, to the set where the extended sign `η` equals `1`. -/
theorem map_norm_eq (TF : F.TopologicalData) (TE : E.TopologicalData) :
    letI := TF.topology
    letI := TE.topology
    letI := TF.valuativeRel
    letI := TE.valuativeRel
    letI := TF.localField
    letI := TE.localField
    letI : FiniteDimensional F.Carrier E.Carrier :=
      Module.Finite.right (Padic p) F.Carrier E.Carrier
    letI := borel F.Carrier
    letI := borel E.Carrier
    ∀ [IsModuleTopology F.Carrier E.Carrier] (η : Quasicharacter F.Carrier)
      (μF : AdditiveHaarMeasure F.Carrier) (μE : AdditiveHaarMeasure E.Carrier),
      IsNormSign E.Carrier η →
      ∃ r : ℝ≥0, r ≠ 0 ∧ μE.measure.map (Algebra.norm F.Carrier : E.Carrier → F.Carrier) =
        r • μF.measure.restrict
          {y | LocalFactor.PadicAbelian.characterExtension TF η y = 1} := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : BorelSpace E.Carrier := ⟨rfl⟩
  have := LocalFieldTopology.t2Space F.Carrier
  have := LocalFieldTopology.t2Space E.Carrier
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := E.Carrier)
  intro _ η μF μE hη
  set N : E.Carrier → F.Carrier := ⇑(Algebra.norm F.Carrier : E.Carrier →* F.Carrier) with hNdef
  have hNc : Continuous N := continuous_algebraNorm
  have hNm : Measurable N := hNc.measurable
  set ν := μE.measure.map N with hνdef
  set d : F.Carrierˣ →* ℝ≥0 := distribHaarChar F.Carrier with hddef
  set S := normSubgroup F.Carrier E.Carrier
  set H := {y : F.Carrier | LocalFactor.PadicAbelian.characterExtension TF η y = 1}
  have hH : ∀ y, y ∈ H ↔ ∃ h : y ≠ 0, Units.mk0 y h ∈ S :=
    characterExtension_eq_one_iff (E := E) TF η hη
  have hHm : MeasurableSet H :=
    (measurable_characterExtension TF η) (measurableSet_singleton 1)
  -- the norm is proper
  have hfin : ∀ K : Set F.Carrier, IsCompact K → μE.measure (N ⁻¹' K) < ⊤ := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.bddAbove_image TF.continuous_normalizedAbs.continuousOn
    refine lt_of_le_of_lt (measure_mono ?_)
      (Whittaker.JPSDilationAssembly.isCompact_le TE R).measure_lt_top
    intro z hz
    have h := hR ⟨N z, hz, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rwa [hNdef, normalizedAbs_relative_norm F E TF TE] at h
  have hE0 : μE.measure {0} = 0 := measure_singleton 0
  have hN0 : N ⁻¹' {0} = {0} := by
    ext z
    simp [hNdef, Algebra.norm_eq_zero_iff]
  -- the sign and a non-norm
  obtain ⟨t0, ht0⟩ : ∃ t0 : F.Carrierˣ, η t0 ≠ 1 := by
    by_contra h
    push Not at h
    exact hη.1 (ContinuousMonoidHom.ext h)
  have ht0' : η t0 = -1 := normSign_eq_neg_one η hη.2.1 t0 ht0
  have ht0S : t0 ∉ S := fun h => ht0 ((hη.2.2 t0).mpr h)
  have hcoset : ∀ u : F.Carrierˣ, u ∈ S ∨ u * t0⁻¹ ∈ S := by
    intro u
    by_cases hu : u ∈ S
    · exact Or.inl hu
    · right
      have hu' : η u = -1 := normSign_eq_neg_one η hη.2.1 u (fun h => hu ((hη.2.2 u).mp h))
      apply (hη.2.2 _).mp
      rw [map_mul, map_inv, hu', ht0']
      simp
  have hsq : t0 * t0 ∈ S := by
    refine ⟨Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom t0, ?_⟩
    ext
    simp [normUnits, Algebra.norm_algebraMap,
      Algebra.IsQuadraticExtension.finrank_eq_two F.Carrier E.Carrier, pow_two]
  -- scaling of the pushforward by norms
  let φ : F.Carrierˣ → F.Carrier → F.Carrier := fun a y => (a : F.Carrier) * y
  have hφm : ∀ a, Measurable (φ a) := fun a => (continuous_const.mul continuous_id).measurable
  have hφae : ∀ a (m : Measure F.Carrier), AEMeasurable (φ a) m := fun a m => (hφm a).aemeasurable
  have hφφ : ∀ a b, φ a ∘ φ b = φ (a * b) := by
    intro a b
    funext y
    simp [φ, mul_assoc]
  have hmapφφ : ∀ (m : Measure F.Carrier) a b, (m.map (φ b)).map (φ a) = m.map (φ (a * b)) := by
    intro m a b
    rw [Measure.map_map (hφm a) (hφm b), hφφ]
  have hL1 : ∀ w ∈ S, ν.map (φ w) = (d w)⁻¹ • ν := by
    rintro w ⟨z, rfl⟩
    have hcomp : φ (normUnits F.Carrier E.Carrier z) ∘ N = N ∘ fun x => (z : E.Carrier) * x := by
      funext x
      simp [φ, hNdef, normUnits]
    have hzm : Measurable fun x : E.Carrier => (z : E.Carrier) * x :=
      (continuous_const.mul continuous_id).measurable
    rw [hνdef, Measure.map_map (hφm _) hNm, hcomp, ← Measure.map_map hNm hzm,
      map_mul_left_addHaar_algebra (F := F.Carrier) μE.measure z,
      Measure.map_smul _ hNm.aemeasurable]
    rfl
  set n := ν + d t0 • ν.map (φ t0) with hndef
  have hdpos : ∀ a, d a ≠ 0 := fun a => (distribHaarChar_pos (g := a)).ne'
  have hn : ∀ u : F.Carrierˣ, n.map (fun x => (u : F.Carrier) * x) = (d u)⁻¹ • n := by
    intro u
    change n.map (φ u) = _
    rw [hndef, Measure.map_add _ _ (hφm u), Measure.map_smul _ (hφae _ _), hmapφφ]
    rcases hcoset u with hu | hu
    · have h1 : ν.map (φ (u * t0)) = (d u)⁻¹ • ν.map (φ t0) := by
        rw [mul_comm, ← hmapφφ, hL1 u hu, Measure.map_smul _ (hφae _ _)]
      rw [hL1 u hu, h1, smul_add, smul_smul, smul_smul, mul_comm]
    · set w := u * t0⁻¹ with hwdef
      have hw : u = t0 * w := by rw [hwdef, mul_comm u, ← mul_assoc, mul_inv_cancel, one_mul]
      have hw2 : u * t0 = w * (t0 * t0) := by rw [hwdef]; group
      have h1 : ν.map (φ u) = (d w)⁻¹ • ν.map (φ t0) := by
        rw [hw, ← hmapφφ, hL1 w hu, Measure.map_smul _ (hφae _ _)]
      have h2 : ν.map (φ (u * t0)) = (d w)⁻¹ • (d (t0 * t0))⁻¹ • ν := by
        rw [hw2, ← hmapφφ, hL1 _ hsq, Measure.map_smul _ (hφae _ _), hL1 w hu, smul_comm]
      rw [h1, h2, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
      have hdu : d u = d t0 * d w := by rw [hw, map_mul]
      have hdt : d (t0 * t0) = d t0 * d t0 := map_mul _ _ _
      congr 2
      · rw [hdu, hdt]
        field_simp [hdpos w, hdpos t0]
      · rw [hdu]
        field_simp [hdpos w, hdpos t0]
  -- `n` is a multiple of Haar measure
  have hpre : ∀ (a : F.Carrierˣ) (K : Set F.Carrier), IsCompact K → IsCompact (φ a ⁻¹' K) := by
    intro a K hK
    have he : φ a ⁻¹' K = Homeomorph.mulLeft₀ (a : F.Carrier) a.ne_zero ⁻¹' K := rfl
    rw [he]
    exact (Homeomorph.mulLeft₀ (a : F.Carrier) a.ne_zero).isCompact_preimage.mpr hK
  have hνK : ∀ K : Set F.Carrier, IsCompact K → ν K < ⊤ := by
    intro K hK
    rw [hνdef, Measure.map_apply hNm hK.isClosed.measurableSet]
    exact hfin K hK
  have : IsFiniteMeasureOnCompacts n := by
    refine ⟨fun K hK => ?_⟩
    rw [hndef, Measure.add_apply, Measure.smul_apply,
      Measure.map_apply (hφm t0) hK.isClosed.measurableSet]
    refine ENNReal.add_lt_top.mpr ⟨hνK K hK, ?_⟩
    rw [ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hνK _ (hpre t0 K hK))
  have hn0 : n {0} = 0 := by
    have hν0 : ν {0} = 0 := by
      rw [hνdef, Measure.map_apply hNm (measurableSet_singleton 0), hN0, hE0]
    have hφ0 : φ t0 ⁻¹' {0} = {0} := by
      ext y
      simp [φ, t0.ne_zero]
    rw [hndef, Measure.add_apply, Measure.smul_apply,
      Measure.map_apply (hφm t0) (measurableSet_singleton 0), hφ0, hν0]
    simp
  obtain ⟨r, hr⟩ := eq_smul_addHaar_of_map_mul_left μF.measure n hn0 hn
  -- restriction to the norms
  have hνH : ν Hᶜ = 0 := by
    rw [hνdef, Measure.map_apply hNm hHm.compl]
    refine measure_mono_null (fun z hz => ?_) hE0
    by_contra hz0
    apply hz
    rw [hH]
    have hNz : N z ≠ 0 := by
      simpa [hNdef, Algebra.norm_eq_zero_iff] using hz0
    refine ⟨hNz, ⟨Units.mk0 z hz0, ?_⟩⟩
    ext
    simp [normUnits, hNdef]
    rfl
  have hνt0H : (ν.map (φ t0)) H = 0 := by
    rw [Measure.map_apply (hφm t0) hHm, hνdef, Measure.map_apply hNm ((hφm t0) hHm)]
    refine measure_mono_null (fun z hz => ?_) hE0
    by_contra hz0
    simp only [Set.mem_preimage] at hz
    obtain ⟨h0, hS⟩ := (hH _).mp hz
    apply ht0S
    have hmk : Units.mk0 (φ t0 (N z)) h0 =
        t0 * normUnits F.Carrier E.Carrier (Units.mk0 z hz0) := by
      ext
      simp only [φ, normUnits, hNdef, Units.val_mul, Units.val_mk0, Units.coe_map]
      rfl
    rw [hmk] at hS
    have := S.mul_mem hS (S.inv_mem ⟨Units.mk0 z hz0, rfl⟩)
    simpa using this
  have hνres : ν = n.restrict H := by
    rw [hndef, Measure.restrict_add, Measure.restrict_smul,
      Measure.restrict_eq_zero.mpr hνt0H, smul_zero, add_zero]
    exact (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hνH)).symm
  refine ⟨r, ?_, ?_⟩
  · rintro rfl
    have hpos : 0 < ν Set.univ := by
      rw [hνdef, Measure.map_apply hNm MeasurableSet.univ, Set.preimage_univ]
      exact isOpen_univ.measure_pos μE.measure Set.univ_nonempty
    rw [hνres, hr, zero_smul, Measure.restrict_zero] at hpos
    simp at hpos
  · rw [hνres, hr, Measure.restrict_smul]

/-- The extended sign has absolute value at most one. -/
theorem norm_characterExtension_sign_le {q : ℕ} [Fact q.Prime] {K : PadicField.{u} q}
    (T : K.TopologicalData) :
    letI := T.topology
    ∀ (η : Quasicharacter K.Carrier), (∀ a, (η a) ^ 2 = 1) → ∀ y,
      ‖LocalFactor.PadicAbelian.characterExtension T η y‖ ≤ 1 := by
  let := T.topology
  intro η hη y
  classical
  by_cases hy : y = 0
  · simp [LocalFactor.PadicAbelian.characterExtension, hy]
  · simp only [LocalFactor.PadicAbelian.characterExtension, hy, dite_false]
    have h := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (hη (Units.mk0 y hy))
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
    rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
    exact h.le

/-- **Integration along the norm.** For an integrable function `G` on `F`,
`∫_E G(N z) dz = (r/2) (∫_F G + ∫_F η G)`, with the constant `r` of `map_norm_eq`. -/
theorem integral_comp_norm (TF : F.TopologicalData) (TE : E.TopologicalData) :
    letI := TF.topology
    letI := TE.topology
    letI := TF.valuativeRel
    letI := TE.valuativeRel
    letI := TF.localField
    letI := TE.localField
    letI : FiniteDimensional F.Carrier E.Carrier :=
      Module.Finite.right (Padic p) F.Carrier E.Carrier
    letI := borel F.Carrier
    letI := borel E.Carrier
    ∀ [IsModuleTopology F.Carrier E.Carrier] (η : Quasicharacter F.Carrier)
      (μF : AdditiveHaarMeasure F.Carrier) (μE : AdditiveHaarMeasure E.Carrier),
      IsNormSign E.Carrier η →
      ∃ r : ℝ, 0 < r ∧ ∀ G : F.Carrier → ℂ, Integrable G μF.measure →
        ∫ z, G (Algebra.norm F.Carrier z) ∂μE.measure =
          (r : ℂ) / 2 * ((∫ y, G y ∂μF.measure) +
            ∫ y, LocalFactor.PadicAbelian.characterExtension TF η y * G y ∂μF.measure) := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  have : BorelSpace E.Carrier := ⟨rfl⟩
  have := LocalFieldTopology.t2Space F.Carrier
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := F.Carrier)
  intro _ η μF μE hη
  obtain ⟨r, hr0, hr⟩ := map_norm_eq TF TE η μF μE hη
  refine ⟨r, lt_of_le_of_ne r.2 (fun h => hr0 (NNReal.eq h.symm)), fun G hG => ?_⟩
  set H := {y : F.Carrier | LocalFactor.PadicAbelian.characterExtension TF η y = 1}
  have hHm : MeasurableSet H :=
    (measurable_characterExtension TF η) (measurableSet_singleton 1)
  have hNm : Measurable (Algebra.norm F.Carrier : E.Carrier → F.Carrier) :=
    continuous_algebraNorm.measurable
  have hG' : AEStronglyMeasurable G (μE.measure.map (Algebra.norm F.Carrier)) := by
    rw [hr]
    exact (hG.aestronglyMeasurable.restrict).smul_measure _
  set e := LocalFactor.PadicAbelian.characterExtension TF η
  have hem : Measurable e := measurable_characterExtension TF η
  have hindic : (H.indicator G) =ᵐ[μF.measure] fun y => (1 + e y) / 2 * G y := by
    have h0 : ∀ᵐ y ∂μF.measure, y ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with y hy
    by_cases hyH : y ∈ H
    · have he : e y = 1 := hyH
      rw [Set.indicator_of_mem hyH, he]
      ring
    · rw [Set.indicator_of_notMem hyH]
      have he : e y = -1 := by
        have hne : η (Units.mk0 y hy) ≠ 1 := by
          intro h1
          apply hyH
          change e y = 1
          simp [e, LocalFactor.PadicAbelian.characterExtension, hy, h1]
        have := normSign_eq_neg_one η hη.2.1 _ hne
        simp [e, LocalFactor.PadicAbelian.characterExtension, hy, this]
      rw [he]
      ring
  have heG : Integrable (fun y => e y * G y) μF.measure :=
    hG.bdd_mul hem.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_characterExtension_sign_le TF η hη.2.1))
  rw [← integral_map hNm.aemeasurable hG', hr, integral_smul_nnreal_measure,
    ← integral_indicator hHm, integral_congr_ae hindic]
  have hsplit : (fun y => (1 + e y) / 2 * G y) = fun y => (1 / 2 : ℂ) * (G y + e y * G y) := by
    funext y
    ring
  rw [hsplit, integral_const_mul, integral_add hG heG, NNReal.smul_def, Complex.real_smul]
  ring

/-- **Zeta integrals along the norm.** Whenever `r` satisfies the integration formula of
`integral_comp_norm`, the zeta integral over `E` of `g ∘ N` against `χ ∘ N` is `r / 2` times
the sum of the zeta integrals over `F` of `g` against `χ` and against `χ η`. -/
theorem zeta_comp_norm (TF : F.TopologicalData) (TE : E.TopologicalData) :
    letI := TF.topology
    letI := TE.topology
    letI := TF.valuativeRel
    letI := TE.valuativeRel
    letI := TF.localField
    letI := TE.localField
    letI : FiniteDimensional F.Carrier E.Carrier :=
      Module.Finite.right (Padic p) F.Carrier E.Carrier
    letI := borel F.Carrier
    letI := borel E.Carrier
    ∀ [IsModuleTopology F.Carrier E.Carrier] (η : Quasicharacter F.Carrier)
      (μF : AdditiveHaarMeasure F.Carrier) (μE : AdditiveHaarMeasure E.Carrier) (r : ℝ),
      (∀ G : F.Carrier → ℂ, Integrable G μF.measure →
        ∫ z, G (Algebra.norm F.Carrier z) ∂μE.measure =
          (r : ℂ) / 2 * ((∫ y, G y ∂μF.measure) +
            ∫ y, LocalFactor.PadicAbelian.characterExtension TF η y * G y ∂μF.measure)) →
      ∀ (g : F.Carrier → ℂ) (χ : Quasicharacter F.Carrier) (s : ℂ),
        Integrable (LocalFactor.PadicAbelian.zetaIntegrand TF g χ s) μF.measure →
        LocalFactor.PadicAbelian.zeta TE μE.measure (fun z => g (Algebra.norm F.Carrier z))
            (χ.comp (localNorm TF TE)) s =
          (r : ℂ) / 2 * (LocalFactor.PadicAbelian.zeta TF μF.measure g χ s +
            LocalFactor.PadicAbelian.zeta TF μF.measure g (χ * η) s) := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  intro _ η μF μE r hr g χ s hint
  classical
  have hpt : ∀ z : E.Carrier,
      LocalFactor.PadicAbelian.zetaIntegrand TE (fun z => g (Algebra.norm F.Carrier z))
          (χ.comp (localNorm TF TE)) s z =
        LocalFactor.PadicAbelian.zetaIntegrand TF g χ s (Algebra.norm F.Carrier z) := by
    intro z
    by_cases hz : z = 0
    · simp [LocalFactor.PadicAbelian.zetaIntegrand, hz]
    · have hN : Algebra.norm F.Carrier z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz
      have hu : localNorm TF TE (Units.mk0 z hz) = Units.mk0 (Algebra.norm F.Carrier z) hN :=
        Units.ext rfl
      simp only [LocalFactor.PadicAbelian.zetaIntegrand, hz, hN,
        LocalFactor.PadicAbelian.characterExtension, dite_false, ContinuousMonoidHom.comp_toFun,
        normalizedAbs_relative_norm F E TF TE z]
      rw [hu]
  have hmul : ∀ y : F.Carrier,
      LocalFactor.PadicAbelian.characterExtension TF η y *
          LocalFactor.PadicAbelian.zetaIntegrand TF g χ s y =
        LocalFactor.PadicAbelian.zetaIntegrand TF g (χ * η) s y := by
    intro y
    by_cases hy : y = 0
    · simp [LocalFactor.PadicAbelian.zetaIntegrand, hy]
    · simp only [LocalFactor.PadicAbelian.zetaIntegrand, hy,
        LocalFactor.PadicAbelian.characterExtension, dite_false, ContinuousMonoidHom.mul_apply,
        Units.val_mul, ite_false]
      ring
  unfold LocalFactor.PadicAbelian.zeta
  simp_rw [hpt]
  rw [hr _ hint]
  simp_rw [hmul]

end Pushforward

end Langlands.Endoscopy.SU21.NormInduction
