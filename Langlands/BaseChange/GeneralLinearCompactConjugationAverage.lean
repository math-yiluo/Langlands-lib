import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.BaseChange.GeneralLinearTriangularConjugationMeasure
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity

/-! # Compact conjugation averages on `GL_n` -/

noncomputable section

open MeasureTheory Matrix Set Topology
open scoped ENNReal NNReal

namespace Langlands.BaseChange

universe u

/-- On a compact set of units, Haar measure and additive Haar measure in unit
coordinates bound each other up to positive finite constants. -/
private theorem restrict_haar_comap_comparison {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [TotallyDisconnectedSpace Aˣ] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (hval : IsOpenEmbedding (Units.val : Aˣ → A)) (μ : Measure A) [μ.IsAddHaarMeasure]
    (η : Measure Aˣ) [η.IsHaarMeasure] (K : Set Aˣ) (hK : IsCompact K) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₂ ∧ η.restrict K ≤ (c₁ : ℝ≥0∞) • (μ.comap Units.val).restrict K ∧
      (c₂ : ℝ≥0∞) • (μ.comap Units.val).restrict K ≤ η.restrict K := by
  obtain ⟨w, hwpos, -, hw⟩ := HarmonicAnalysis.UnitConjugation.unitHaarDensity hval μ
  let ν := μ.comap (Units.val : Aˣ → A)
  let νG := ν.withDensity (fun g => (w g : ℝ≥0∞))
  have : LocallyCompactSpace Aˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  have : T2Space Aˣ := hval.isEmbedding.t2Space
  have : νG.IsHaarMeasure := hw
  let κ := Measure.haarScalarFactor η νG
  have hκ : η = κ • νG := Measure.isMulLeftInvariant_eq_smul η νG
  have hκ0 : κ ≠ 0 := by
    intro h0
    have hne := isOpen_univ.measure_ne_zero η univ_nonempty
    rw [hκ, h0, zero_smul, Measure.coe_zero, Pi.zero_apply] at hne
    exact hne rfl
  have hKm := hK.measurableSet
  obtain ⟨wK, hwK⟩ := (hK.image w.continuous).bddAbove
  obtain ⟨wm, hwm, hwmK⟩ := hK.exists_forall_le' (f := fun g => w g) w.continuous.continuousOn
    (a := 0) (fun g _ => hwpos g)
  have hνG : η.restrict K = (κ : ℝ≥0∞) • (ν.restrict K).withDensity (fun g => (w g : ℝ≥0∞)) := by
    rw [hκ, Measure.restrict_smul, restrict_withDensity hKm]
    rfl
  refine ⟨κ * wK, κ * wm, mul_pos (pos_iff_ne_zero.mpr hκ0) hwm, ?_, ?_⟩
  · rw [hνG, ENNReal.coe_mul, mul_smul]
    gcongr
    rw [← withDensity_const]
    refine withDensity_mono (ae_restrict_of_forall_mem hKm fun g hg => ?_)
    exact ENNReal.coe_le_coe.mpr (hwK ⟨g, hg, rfl⟩)
  · rw [hνG, ENNReal.coe_mul, mul_smul]
    gcongr
    rw [← withDensity_const]
    refine withDensity_mono (ae_restrict_of_forall_mem hKm fun g hg => ?_)
    exact ENNReal.coe_le_coe.mpr (hwmK g hg)

/-- Set integrals against an additive measure pulled back to the units. -/
private theorem setLIntegral_comap_units {A : Type*} [Monoid A] [MeasurableSpace A]
    [MeasurableSpace Aˣ] (hval : MeasurableEmbedding (Units.val : Aˣ → A)) (μ : Measure A)
    (s : Set Aˣ) (g : A → ℝ≥0∞) :
    ∫⁻ x in s, g x.val ∂(μ.comap Units.val) = ∫⁻ X in Units.val '' s, g X ∂μ := by
  have h1 : ((μ.comap Units.val).restrict s).map Units.val = μ.restrict (Units.val '' s) := by
    have h := hval.restrict_map (μ.comap Units.val) (Units.val '' s)
    rw [Set.preimage_image_eq s Units.val_injective, hval.map_comap,
      Measure.restrict_restrict' hval.measurableSet_range,
      Set.inter_eq_left.mpr (Set.image_subset_range _ _)] at h
    exact h.symm
  rw [← hval.lintegral_map (μ := (μ.comap Units.val).restrict s) g, h1]

/-- On compact sets of torus parameters and conjugators, and a compact open set
of invertible upper triangular matrices, the conjugation average of a function
that is invariant under left multiplication by that set is bounded by a uniform
constant times `|D(t)|^{-1/2}` times its integral over a fixed compact set. -/
def GeneralLinearCompactConjugationAverageStatement.{v} : Prop :=
  ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (T : WeylTorus F n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
    (S : Set T.val) (U : Set (GeneralLinear.upperTriangularSubgroup n F))
    (K : Set (GeneralLinear n F)), IsCompact S → IsCompact U → IsOpen U → U.Nonempty →
    IsCompact K →
    ∃ (Ω : Set (GeneralLinear n F)) (C : ℝ), IsCompact Ω ∧ 0 ≤ C ∧
      ∀ t ∈ S, weylDiscriminant t.val ≠ 0 →
      ∀ φ : GeneralLinear n F → ℝ≥0∞, Measurable φ →
        (∀ p ∈ U, ∀ y, φ (p.val * y) = φ y) →
        ∫⁻ k in K, φ (k⁻¹ * t.val * k) ∂μG ≤
          ENNReal.ofReal (C / Real.sqrt
            (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t.val))) *
            ∫⁻ y in Ω, φ y ∂μG

theorem generalLinearCompactConjugationAverage :
    GeneralLinearCompactConjugationAverageStatement.{u} := by
  intro F _ _ _ _ n T _ _ μG _ S U K hS hU hUo hUn hK
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  have : CompleteSpace F := LocalGalois.localNormedField_complete F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  let : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
  have : BorelSpace (Matrix (Fin n) (Fin n) F) := ⟨rfl⟩
  have hval := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Matrix (Fin n) (Fin n) F)
  have hvalm : MeasurableEmbedding (Units.val : GeneralLinear n F → Matrix (Fin n) (Fin n) F) :=
    hval.measurableEmbedding
  have : TotallyDisconnectedSpace (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have : T2Space (GeneralLinear n F) := LocalFieldTopology.generalLinear_t2Space F n
  -- additive coordinates on upper triangular matrices
  have hTri : IsClosed (upperTriangularSubalgebra F F n : Set (Matrix (Fin n) (Fin n) F)) := by
    have : (upperTriangularSubalgebra F F n : Set (Matrix (Fin n) (Fin n) F)) =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : j < i), {X | X i j = 0} := by
      ext X
      simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
      rfl
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have : LocallyCompactSpace (upperTriangularSubalgebra F F n) :=
    hTri.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : IsTopologicalAddGroup (upperTriangularSubalgebra F F n) :=
    inferInstanceAs (IsTopologicalAddGroup (upperTriangularSubalgebra F F n).toSubmodule)
  let : MeasurableSpace (upperTriangularSubalgebra F F n) := borel _
  have : BorelSpace (upperTriangularSubalgebra F F n) := ⟨rfl⟩
  have : SecondCountableTopology (upperTriangularSubalgebra F F n) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace (upperTriangularSubalgebra F F n) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  let μU : Measure (upperTriangularSubalgebra F F n) := Measure.addHaar
  have : SFinite μU := inferInstance
  let μM : Measure (Matrix (Fin n) (Fin n) F) := Measure.addHaar
  obtain ⟨C₁, hC₁, hmeas⟩ := generalLinearTriangularConjugationMeasure F n T μU μM S U K hS hU hK
  -- the triangular factor in additive coordinates
  let raw (p : GeneralLinear.upperTriangularSubgroup n F) : upperTriangularSubalgebra F F n :=
    ⟨p.val.val, p.property⟩
  have hrawc : Continuous raw :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hraw : IsOpenEmbedding raw := by
    refine ⟨IsEmbedding.of_comp hrawc continuous_subtype_val
      (hval.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
    have hrange : range raw = Subtype.val ⁻¹' range (Units.val : GeneralLinear n F → _) := by
      ext Y
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.val, rfl⟩
      · rintro ⟨g, hg⟩
        refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
        change g.val.IsUpperTriangular
        rw [hg]
        exact Y.property
    rw [hrange]
    exact hval.isOpen_range.preimage continuous_subtype_val
  let UT := raw '' U
  have hUT0 : μU UT ≠ 0 := (hraw.isOpenMap U hUo).measure_ne_zero μU (hUn.image raw)
  have hUTc : IsCompact UT := hU.image hrawc
  have hUTtop : μU UT ≠ ∞ := hUTc.measure_lt_top.ne
  -- the compact set of conjugates
  let conj (x : GeneralLinear.upperTriangularSubgroup n F × T.val × GeneralLinear n F) :
      GeneralLinear n F := x.1.val * (x.2.2⁻¹ * x.2.1.val * x.2.2)
  have hconj : Continuous conj :=
    (continuous_subtype_val.comp continuous_fst).mul
      (((continuous_inv.comp (continuous_snd.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_snd.comp continuous_snd))
  let Ω := conj '' (U ×ˢ S ×ˢ K)
  have hΩ : IsCompact Ω := (hU.prod (hS.prod hK)).image hconj
  obtain ⟨a₁, -, -, hK₁, -⟩ := restrict_haar_comap_comparison hval μM μG K hK
  obtain ⟨-, a₂, ha₂, -, hΩ₂⟩ := restrict_haar_comap_comparison hval μM μG Ω hΩ
  have ha₂0 : (a₂ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha₂.ne'
  let K' : ℝ≥0∞ := a₁ * (μU UT)⁻¹ * (a₂ : ℝ≥0∞)⁻¹
  have hK' : K' ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.inv_ne_top.mpr hUT0)) (ENNReal.inv_ne_top.mpr ha₂0)
  refine ⟨Ω, K'.toReal * C₁, hΩ, mul_nonneg ENNReal.toReal_nonneg hC₁,
    fun t ht hD φ hφ hinv => ?_⟩
  set c := ENNReal.ofReal (C₁ / Real.sqrt
    (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t.val))) with hc
  let ν := μM.comap (Units.val : GeneralLinear n F → Matrix (Fin n) (Fin n) F)
  let ψ : Matrix (Fin n) (Fin n) F → ℝ≥0∞ := Function.extend Units.val φ 0
  have hψ : Measurable ψ := hvalm.measurable_extend hφ measurable_const
  have hψv (g : GeneralLinear n F) : ψ g.val = φ g := Units.val_injective.extend_apply φ 0 g
  let f (q : upperTriangularSubalgebra F F n × Matrix (Fin n) (Fin n) F) :
      Matrix (Fin n) (Fin n) F := q.1.val * (Ring.inverse q.2 * t.val.val * q.2)
  have hInv : Measurable (fun X : Matrix (Fin n) (Fin n) F => Ring.inverse X) := by
    simp_rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hf : Measurable f :=
    (continuous_subtype_val.comp continuous_fst).measurable.mul
      (((hInv.comp measurable_snd).mul measurable_const).mul measurable_snd)
  let g (X : Matrix (Fin n) (Fin n) F) : ℝ≥0∞ := ψ (Ring.inverse X * t.val.val * X)
  have hg : Measurable g := hψ.comp ((hInv.mul measurable_const).mul measurable_id)
  have hconjv (k : GeneralLinear n F) :
      Ring.inverse k.val * t.val.val * k.val = (k⁻¹ * t.val * k).val := by
    rw [Ring.inverse_unit, Units.val_mul, Units.val_mul]
  have hgv (k : GeneralLinear n F) : g k.val = φ (k⁻¹ * t.val * k) := by
    simp only [g, hconjv, hψv]
  let KM := Units.val '' K
  let W := (fun q : GeneralLinear.upperTriangularSubgroup n F × GeneralLinear n F =>
    ((⟨q.1.val.val, q.1.property⟩ : upperTriangularSubalgebra F F n), q.2.val)) '' (U ×ˢ K)
  have hW : W = UT ×ˢ KM := (Set.prod_image_image_eq (m₁ := raw) (m₂ := Units.val)).symm
  have hKMc : IsCompact KM := hK.image Units.continuous_val
  have hWm : MeasurableSet W := by
    rw [hW]
    exact hUTc.measurableSet.prod hKMc.measurableSet
  let ΩM := Units.val '' Ω
  have hΩMm : MeasurableSet ΩM := (hΩ.image Units.continuous_val).measurableSet
  -- Step 1: Haar measure on the conjugator set against additive coordinates
  have h1 : ∫⁻ k in K, φ (k⁻¹ * t.val * k) ∂μG ≤ a₁ * ∫⁻ X in KM, g X ∂μM := by
    rw [← setLIntegral_comap_units hvalm μM K g]
    calc ∫⁻ k in K, φ (k⁻¹ * t.val * k) ∂μG
        ≤ ∫⁻ k, φ (k⁻¹ * t.val * k) ∂((a₁ : ℝ≥0∞) • ν.restrict K) := lintegral_mono' hK₁ le_rfl
      _ = a₁ * ∫⁻ k in K, g k.val ∂ν := by
        rw [lintegral_smul_measure, smul_eq_mul]
        simp only [hgv]
  -- Step 2: the triangular factor contributes its additive volume
  have h2 : μU UT * ∫⁻ X in KM, g X ∂μM =
      ∫⁻ Z, ψ Z ∂(((μU.prod μM).restrict W).map f) := by
    rw [lintegral_map hψ hf]
    calc μU UT * ∫⁻ X in KM, g X ∂μM
        = ∫⁻ q in UT ×ˢ KM, g q.2 ∂(μU.prod μM) := by
          rw [← Measure.prod_restrict, ← lintegral_map hg measurable_snd, Measure.map_snd_prod,
            lintegral_smul_measure, Measure.restrict_apply_univ, smul_eq_mul]
      _ = ∫⁻ q in W, ψ (f q) ∂(μU.prod μM) := by
          rw [hW]
          refine setLIntegral_congr_fun (hUTc.measurableSet.prod hKMc.measurableSet) ?_
          rintro ⟨Y, X⟩ ⟨⟨p, hp, rfl⟩, ⟨k, hk, rfl⟩⟩
          change g k.val = ψ (p.val.val * (Ring.inverse k.val * t.val.val * k.val))
          rw [hgv, hconjv, ← Units.val_mul, hψv, hinv p hp]
  -- Step 3: the pushforward estimate and its compact support
  have h3 : ∫⁻ Z, ψ Z ∂(((μU.prod μM).restrict W).map f) ≤ c * ∫⁻ Z in ΩM, ψ Z ∂μM := by
    have hsupp : ((μU.prod μM).restrict W).map f =
        (((μU.prod μM).restrict W).map f).restrict ΩM := by
      refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
      refine (ae_map_iff hf.aemeasurable hΩMm).mpr (ae_restrict_of_forall_mem hWm ?_)
      rintro _ ⟨⟨p, k⟩, ⟨hp, hk⟩, rfl⟩
      refine ⟨conj (p, t, k), ⟨(p, t, k), ⟨hp, ht, hk⟩, rfl⟩, ?_⟩
      change (p.val * (k⁻¹ * t.val * k)).val = p.val.val * (Ring.inverse k.val * t.val.val * k.val)
      rw [hconjv, Units.val_mul]
    have hbound := hmeas t ht hD
    rw [hsupp]
    calc ∫⁻ Z, ψ Z ∂((((μU.prod μM).restrict W).map f).restrict ΩM)
        ≤ ∫⁻ Z, ψ Z ∂((c • μM).restrict ΩM) :=
          lintegral_mono' (Measure.restrict_mono subset_rfl hbound) le_rfl
      _ = c * ∫⁻ Z in ΩM, ψ Z ∂μM := by
          rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  -- Step 4: back to Haar measure on the compact set of conjugates
  have h4 : ∫⁻ Z in ΩM, ψ Z ∂μM ≤ (a₂ : ℝ≥0∞)⁻¹ * ∫⁻ y in Ω, φ y ∂μG := by
    rw [← setLIntegral_comap_units hvalm μM Ω ψ]
    simp only [hψv]
    have h := lintegral_mono' hΩ₂ (le_refl φ)
    rw [lintegral_smul_measure] at h
    calc ∫⁻ y in Ω, φ y ∂ν
        = (a₂ : ℝ≥0∞)⁻¹ * ((a₂ : ℝ≥0∞) * ∫⁻ y in Ω, φ y ∂ν) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha₂0 ENNReal.coe_ne_top, one_mul]
      _ ≤ (a₂ : ℝ≥0∞)⁻¹ * ∫⁻ y in Ω, φ y ∂μG := mul_le_mul_right h _
  -- Combine
  have h23 : ∫⁻ X in KM, g X ∂μM ≤ (μU UT)⁻¹ * (c * ((a₂ : ℝ≥0∞)⁻¹ * ∫⁻ y in Ω, φ y ∂μG)) := by
    calc ∫⁻ X in KM, g X ∂μM
        = (μU UT)⁻¹ * (μU UT * ∫⁻ X in KM, g X ∂μM) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hUT0 hUTtop, one_mul]
      _ ≤ (μU UT)⁻¹ * (c * ((a₂ : ℝ≥0∞)⁻¹ * ∫⁻ y in Ω, φ y ∂μG)) := by
          rw [h2]
          exact mul_le_mul_right (h3.trans (mul_le_mul_right h4 _)) _
  have hfinal : ENNReal.ofReal (K'.toReal * C₁ / Real.sqrt
      (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t.val))) = K' * c := by
    rw [mul_div_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK']
  rw [hfinal]
  calc ∫⁻ k in K, φ (k⁻¹ * t.val * k) ∂μG
      ≤ a₁ * ((μU UT)⁻¹ * (c * ((a₂ : ℝ≥0∞)⁻¹ * ∫⁻ y in Ω, φ y ∂μG))) :=
        h1.trans (mul_le_mul_right h23 _)
    _ = K' * c * ∫⁻ y in Ω, φ y ∂μG := by
        simp only [K']
        ring

end Langlands.BaseChange
