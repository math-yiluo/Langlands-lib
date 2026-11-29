import Langlands.JacquetLanglands.DivisionWeylMeasures

/-! # Comparison of the two Weyl integrals on one matching torus -/

noncomputable section

namespace Langlands.JacquetLanglands.DivisionWeylTorusMatch

open MeasureTheory Measure Set BaseChange QuotientIntegration TraceFormula
open _root_.Topology
open scoped ENNReal NNReal

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

universe u

private theorem weightedIntegral_eq_smul_setIntegral
    {G Q S : Type u} [MeasurableSpace G] [MeasurableSpace Q] [MeasurableSpace S]
    {μ : Measure G} {ν : Measure Q} {τ : Measure S} [SFinite ν] [SFinite τ]
    {p : Q × S → G} (hp : Measurable p) {w : S → ℝ≥0}
    (hw : Measurable w) (hpos : ∀ᵐ t ∂τ, 0 < w t) {d : ℝ≥0∞} (hd : d ≠ ∞)
    (hmap : ((ν.prod τ).withDensity (fun z => (w z.2 : ℝ≥0∞))).map p =
      d • μ.restrict (range p))
    {f : G → ℂ} (hf : Integrable f μ) :
    (∫ t, (w t : ℝ) • ∫ q, f (p (q, t)) ∂ν ∂τ) =
      d.toReal • ∫ g in range p, f g ∂μ := by
  let ρ := (ν.prod τ).withDensity (fun z => (w z.2 : ℝ≥0∞))
  have hfm : Integrable f (ρ.map p) := hmap ▸ hf.integrableOn.smul_measure hd
  have hFubini := Analysis.integral_prod_withDensity_snd hw hpos (hfm.comp_measurable hp)
  calc
    _ = ∫ z, f (p z) ∂ρ := hFubini.2.2.1.symm
    _ = ∫ g, f g ∂(ρ.map p) :=
      (integral_map hp.aemeasurable hfm.aestronglyMeasurable).symm
    _ = _ := by rw [hmap, integral_smul_measure]

section Matching

variable {F D : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [DivisionRing D] [TopologicalSpace D] [IsTopologicalRing D] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ]

private theorem innerIntegrals_eq_of_matchAt
    (μ : Measure (GeneralLinear n F)) (μ' : Measure Dˣ)
    {f : GeneralLinear n F → ℂ} {f' : Dˣ → ℂ} {g : GeneralLinear n F} {z : Dˣ}
    (hm : MatchAt μ μ' f f' g z) {K : Subgroup (GeneralLinear n F)} {K' : Subgroup Dˣ}
    (hK : glCentralizer g = K) (hK' : divisionCentralizer z = K')
    (e : K ≃ₜ* K') (a : K) (ha : a.val = g) (he : (e a).val = z)
    (μK : Measure K) [μK.IsHaarMeasure] [μK.IsMulRightInvariant]
    (μK' : Measure K') [μK'.IsHaarMeasure] [μK'.IsMulRightInvariant]
    (hμK' : μK' = μK.map e)
    (ν : Measure (LeftQuotient K)) (ν' : Measure (LeftQuotient K'))
    (hν : IsCompatible K μ μK ν) (hν' : IsCompatible K' μ' μK' ν')
    (p : LeftQuotient K → GeneralLinear n F) (p' : LeftQuotient K' → Dˣ)
    (hp : ∀ x, p (leftQuotientMap K x) = x⁻¹ * g * x)
    (hp' : ∀ x, p' (leftQuotientMap K' x) = x⁻¹ * z * x) :
    (∫ q, f (p q) ∂ν) = ∫ q, f' (p' q) ∂ν' := by
  subst K
  subst K'
  have hae : a = ⟨g, self_mem_glCentralizer g⟩ := Subtype.ext ha
  have hmeas : IsDivisionAssociatedMeasure g z μK μK' :=
    ⟨e, hae ▸ he, hμK'.symm⟩
  have hleft : (fun q => f (p q)) = twistedOrbitFunction (MonoidHom.id _) g f := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change f (p (leftQuotientMap _ x)) = f (x⁻¹ * g * x)
      rw [hp]
  have hright : (fun q => f' (p' q)) = twistedOrbitFunction (MonoidHom.id _) z f' := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change f' (p' (leftQuotientMap _ x)) = f' (x⁻¹ * z * x)
      rw [hp']
  rw [hleft, hright]
  exact hm μK μK' ν ν' hν hν' hmeas

end Matching

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D] [IsTopologicalRing D]
  {n : ℕ} [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ] {T : WeylTorus F n}
  (M : DivisionWeylTorusMatch (D := D) T)

set_option maxHeartbeats 800000 in
/-- The restrictions of the two integrals to the matching torus images agree. -/
theorem integral_eq_on_orbitImages (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (μ' : Measure Dˣ) [μ'.IsHaarMeasure]
    {f : GeneralLinear n F → ℂ} {f' : Dˣ → ℂ}
    (hf : Integrable f μ) (hf' : Integrable f' μ') (hm : AreMatching μ μ' f f') :
    IsOpen (range T.ordinaryOrbitMap) ∧ IsOpen (range M.orbit) ∧
      (∫ g in range T.ordinaryOrbitMap, f g ∂μ) = ∫ z in range M.orbit, f' z ∂μ' := by
  have : T2Space (GeneralLinear n F) := LocalFieldTopology.generalLinear_t2Space F n
  have : LocallyCompactSpace (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : SecondCountableTopology T.val := IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology T.regularPoints := IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (LeftQuotient T.val) :=
    (leftQuotient_isOpenQuotientMap T.val).secondCountableTopology
  have : LocallyCompactSpace T.val := T.isClosed_val.locallyCompactSpace
  have : LocallyCompactSpace (LeftQuotient T.val) := leftQuotient_locallyCompactSpace T.val
  have : T2Space Dˣ := units_t2Space F D
  have : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  have : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  have : SecondCountableTopology D :=
    (coordinateHomeomorph F D (Module.finBasis F D)).secondCountableTopology
  have : SecondCountableTopology Dˣ :=
    (finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := D)).isEmbedding.secondCountableTopology
  have : μ'.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : μ'.IsMulRightInvariant := divisionUnits_haar_rightInvariant F D μ'
  let H := divisionCentralizer M.unit
  have hH : IsClosed (H : Set Dˣ) := by
    change IsClosed (divisionCentralizer M.unit : Set Dˣ)
    rw [divisionCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := IsInducing.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  obtain ⟨μT, hT₁, hT₂, ν, hν⟩ := T.exists_ordinaryMeasures μ
  let μH := μT.map M.equiv
  have : μH.IsHaarMeasure := M.equiv.isHaarMeasure_map μT
  have : μH.IsMulRightInvariant := isMulRightInvariant_map_continuousMulEquiv M.equiv μT
  have : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν', hν'⟩ := compatibleMeasureExists H hH μ' μH
  have : ν.Regular := hν.regular
  have : ν'.Regular := hν'.regular
  have hlocal := ordinaryWeylHaarLocalPushforwards F n μ T μT ν hν
  have hμ := T.map_ordinaryOrbitMap hlocal
  obtain ⟨hopen', hμ'⟩ := M.divisionWeylMeasure μ' μT μH rfl ν' hν'
  have hS : IsOpen T.regularPoints :=
    (regularSemisimpleOpenConull F n).1.preimage continuous_subtype_val
  let τ := μT.comap (Subtype.val : T.regularPoints → T.val)
  have hval : MeasurableEmbedding (Subtype.val : T.regularPoints → T.val) :=
    MeasurableEmbedding.subtype_coe hS.measurableSet
  have hτ : τ.map (Subtype.val : T.regularPoints → T.val) = μT.restrict T.regularPoints := by
    rw [hval.map_comap, Subtype.range_coe]
  have : SigmaFinite τ :=
    SigmaFinite.of_map _ hval.measurable.aemeasurable (by rw [hτ]; infer_instance)
  have hw : Measurable T.discriminantWeight :=
    (T.isLocallyConstant_discriminantWeight T.weylDiscriminant_ne_zero).continuous.measurable
  have hpos : ∀ᵐ t ∂τ, 0 < T.discriminantWeight t := by
    exact Filter.Eventually.of_forall (fun t =>
      T.discriminantWeight_pos t (T.weylDiscriminant_ne_zero t))
  have hterm (t : T.regularPoints) :
      (∫ q, f (T.ordinaryOrbitMap (q, t)) ∂ν) = ∫ q, f' (M.orbit (q, t)) ∂ν' :=
    innerIntegrals_eq_of_matchAt μ μ'
      (hm.2 t.val.val (M.equiv t.val).val (M.corresponds t))
      (T.glCentralizer_eq_of_regularPoint t) (M.centralizer_eq t)
      M.equiv t.val rfl rfl μT μH rfl ν ν' hν hν' _ _
      (fun x => T.ordinaryOrbitMap_mk x t) (fun x => M.orbit_mk x t)
  have hleft := weightedIntegral_eq_smul_setIntegral T.continuous_ordinaryOrbitMap.measurable
    hw hpos (by simp) hμ hf
  have hright := weightedIntegral_eq_smul_setIntegral M.continuous_orbit.measurable
    hw hpos (by simp) hμ' hf'
  have hd : (Nat.card T.RationalWeylGroup : ℝ≥0∞).toReal ≠ 0 := by
    simp [T.natCard_rationalWeylGroup_pos.ne']
  refine ⟨T.isOpen_range_ordinaryOrbitMap hlocal, hopen', ?_⟩
  have heq := hleft.symm.trans ((integral_congr_ae
    (Filter.Eventually.of_forall (fun t => congrArg ((T.discriminantWeight t : ℝ) • ·)
      (hterm t)))).trans hright)
  have h := congrArg (((Nat.card T.RationalWeylGroup : ℝ≥0∞).toReal)⁻¹ • ·) heq
  simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using h

end Langlands.JacquetLanglands.DivisionWeylTorusMatch
