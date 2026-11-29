import Langlands.JacquetLanglands.DivisionWeylOrbits
import Langlands.JacquetLanglands.DivisionUnitCompactQuotient
import Langlands.BaseChange.ConcordantIntegralComparison

/-! # Haar pushforward for the division-side Weyl map -/

noncomputable section

namespace Langlands.JacquetLanglands.DivisionWeylTorusMatch

open BaseChange Analysis.WeylChart QuotientIntegration MeasureTheory Measure Set
open _root_.Topology
open scoped ENNReal NNReal

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

universe u

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D] [IsTopologicalRing D]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ]
  {n : ℕ} [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  {T : WeylTorus F n} (M : DivisionWeylTorusMatch (D := D) T)

set_option maxHeartbeats 800000 in
/-- With the transported regular torus measure and the common discriminant
density, the division Weyl map pushes forward to Haar measure on its image
times the ordinary rational Weyl order. -/
theorem divisionWeylMeasure (μ : Measure Dˣ) [μ.IsHaarMeasure]
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (μH : Measure (divisionCentralizer M.unit)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (hμH : μH = μT.map M.equiv)
    (ν : Measure (LeftQuotient (divisionCentralizer M.unit)))
    (hν : IsCompatible (divisionCentralizer M.unit) μ μH ν) :
    IsOpen (range M.orbit) ∧
      ((ν.prod (μT.comap (Subtype.val : T.regularPoints → T.val))).withDensity
        fun p => (T.discriminantWeight p.2 : ℝ≥0∞)).map M.orbit =
        (Nat.card T.RationalWeylGroup : ℝ≥0∞) • μ.restrict (range M.orbit) := by
  classical
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : NormedRing D := finiteAlgebraNormedRing F D
  let : NormedAlgebra F D := finiteAlgebraNormedAlgebra F D
  let : ProperSpace D := FiniteDimensional.proper F D
  let : CompleteSpace D := complete_of_proper
  let : IsUltrametricDist D := finiteAlgebraNormedRing_ultrametric F D
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let H := divisionCentralizer M.unit
  let Q := LeftQuotient H
  let S := T.regularPoints
  have : SecondCountableTopology Dˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have : SecondCountableTopology H := IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology Q :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  have : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  have : SecondCountableTopology T.val := IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology S := IsInducing.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace Dˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : μ.IsMulRightInvariant := divisionUnits_haar_rightInvariant F D μ
  have : LocallyCompactSpace Q := leftQuotient_locallyCompactSpace H
  have hHclosed : IsClosed (H : Set Dˣ) := by
    change IsClosed (divisionCentralizer M.unit : Set Dˣ)
    rw [divisionCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace H := hHclosed.locallyCompactSpace
  have : T2Space (GeneralLinear n F) := LocalFieldTopology.generalLinear_t2Space F n
  have : LocallyCompactSpace (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have : LocallyCompactSpace T.val := T.isClosed_val.locallyCompactSpace
  have : ν.Regular := hν.regular
  have hS : IsOpen S :=
    (regularSemisimpleOpenConull F n).1.preimage continuous_subtype_val
  let r : S → H := M.equiv ∘ Subtype.val
  have hr : IsOpenEmbedding r :=
    M.equiv.toHomeomorph.isOpenEmbedding.comp hS.isOpenEmbedding_subtypeVal
  let ι : Q × S → Q × H := Prod.map id r
  have hι : IsOpenEmbedding ι := IsOpenEmbedding.id.prodMap hr
  have hcomm : ∀ a b : H, a * b = b * a := M.commute
  have horbit : M.orbit = orbitMap hcomm ∘ ι := by
    funext p
    obtain ⟨q, t⟩ := p
    induction q using Quotient.inductionOn with
    | h x => rfl
  let τ := μT.comap (Subtype.val : S → T.val)
  let ρ₀ := ν.prod τ
  let ρ := ρ₀.withDensity (fun p => (T.discriminantWeight p.2 : ℝ≥0∞))
  have hval : MeasurableEmbedding (Subtype.val : S → T.val) :=
    MeasurableEmbedding.subtype_coe hS.measurableSet
  have hτ : τ.map (Subtype.val : S → T.val) = μT.restrict S := by
    rw [hval.map_comap, Subtype.range_coe]
  have : SigmaFinite τ :=
    SigmaFinite.of_map _ hval.measurable.aemeasurable (by rw [hτ]; infer_instance)
  have hτr : τ.map r = μH.restrict (range r) := by
    let e := M.equiv.toHomeomorph.toMeasurableEquiv
    have he : ⇑e = ⇑M.equiv := rfl
    have hmeas : Measurable (⇑M.equiv) := M.equiv.continuous.measurable
    have hrange : range r = M.equiv '' S := by
      change range (M.equiv ∘ (Subtype.val : S → T.val)) = _
      rw [range_comp, Subtype.range_coe]
    rw [hrange, show r = M.equiv ∘ Subtype.val from rfl, ← map_map hmeas hval.measurable, hτ,
      hμH, ← he, e.restrict_map, e.injective.preimage_image]
  have hρ₀ : ρ₀.map ι = (ν.prod μH).restrict (univ ×ˢ range r) := by
    rw [← Measure.map_prod_map ν _ measurable_id hr.continuous.measurable, Measure.map_id, hτr,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hlocal (p : Q × S) : ∃ V : Set (Q × S), p ∈ V ∧ IsOpen V ∧
      IsOpenEmbedding (fun z : V => M.orbit z.val) ∧
      (ρ.restrict V).map M.orbit = μ.restrict (M.orbit '' V) := by
    obtain ⟨q, t⟩ := p
    obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap H x = q := Quotient.exists_rep q
    let z := (M.equiv t.val).val
    have hc : Corresponds F D t.val.val z := M.corresponds t
    have hcompl : IsCompl (defect F z).ker (defect F z).range :=
      (division_adjointDefect_of_corresponds hc).1
    let hz := isRegularPosition_of_isCompl hcompl
    have hH : H = torusGroup z := (M.centralizer_eq t).symm.trans
      (divisionCentralizer_eq_centralizer z)
    have hscale : chartScale hz = (residueAbsoluteNNReal F (weylDiscriminant t.val.val))⁻¹ := by
      apply chartScale_eq_of_map
      have hdet : (chartDifferential hz).toLinearEquiv.toLinearMap.det =
          weylDiscriminant t.val.val := by
        rw [chartDifferential_eq hz hcompl]
        exact det_projection_sub_of_corresponds hc hcompl
      have hd := map_linearEquiv_residueAbsolute F (ringHaar hz) (chartDifferential hz)
      rw [hdet] at hd
      exact hd
    let w₀ := T.discriminantWeight t
    have hw₀ : w₀ = residueAbsoluteNNReal F (weylDiscriminant t.val.val) := rfl
    have hw : (w₀ : ℝ≥0∞) * (chartScale hz : ℝ≥0∞) = 1 := by
      rw [hscale, ← hw₀, ← ENNReal.coe_mul,
        mul_inv_cancel₀ (T.discriminantWeight_pos t (T.weylDiscriminant_ne_zero t)).ne',
        ENNReal.coe_one]
    let U := T.discriminantWeight ⁻¹' {w₀}
    have hU : IsOpen U :=
      (T.isLocallyConstant_discriminantWeight T.weylDiscriminant_ne_zero).isOpen_fiber w₀
    let N : Set (Q × H) := univ ×ˢ (r '' U)
    have hN : N ∈ 𝓝 (leftQuotientMap H x, r t) :=
      (isOpen_univ.prod (hr.isOpenMap _ hU)).mem_nhds
        ⟨trivial, t, rfl, rfl⟩
    obtain ⟨W, hWN, hWo, hW0, hWemb, hWmap⟩ :=
      exists_orbitMap_localPushforward_of_eq hz hH hcomm μ μH ν hν x (r t) rfl hN
    have hWsub : W ⊆ range ι := by
      intro p hp
      obtain ⟨_, s, _, hs⟩ := hWN hp
      exact ⟨(p.1, s), Prod.ext rfl hs⟩
    let V := ι ⁻¹' W
    have hVo : IsOpen V := hWo.preimage hι.continuous
    refine ⟨V, hW0, hVo, ?_, ?_⟩
    · have heq : (fun z : V => M.orbit z.val) =
          (fun z : W => orbitMap hcomm z.val) ∘ W.restrictPreimage ι := by
        funext z
        rw [horbit]
        rfl
      rw [heq]
      exact hWemb.comp (hι.restrictPreimage W)
    · have hweight : ρ.restrict V = (w₀ : ℝ≥0∞) • ρ₀.restrict V := by
        rw [restrict_withDensity hVo.measurableSet, ← withDensity_const]
        apply withDensity_congr_ae
        filter_upwards [ae_restrict_mem hVo.measurableSet] with p hp
        obtain ⟨_, s, hsU, hs⟩ := hWN hp
        have heq : s = p.2 := hr.injective hs
        exact congrArg _ (Set.mem_singleton_iff.mp (heq ▸ hsU))
      have hmapι : (ρ₀.restrict V).map ι = (ν.prod μH).restrict W := by
        rw [← hι.measurableEmbedding.restrict_map, hρ₀, Measure.restrict_restrict hWo.measurableSet]
        congr 1
        apply inter_eq_left.mpr
        intro p hp
        obtain ⟨_, s, _, hs⟩ := hWN hp
        exact ⟨trivial, s, hs⟩
      have hcmeas : Measurable (orbitMap hcomm) := (continuous_orbitMap hcomm).measurable
      have himage : M.orbit '' V = orbitMap hcomm '' W := by
        rw [horbit, image_comp, image_preimage_eq_of_subset hWsub]
      rw [hweight, himage, horbit, Measure.map_smul,
        ← Measure.map_map hcmeas hι.continuous.measurable, hmapι, hWmap, smul_smul, hw, one_smul]
      exact (hcmeas.comp hι.continuous.measurable).aemeasurable
  refine ⟨?_, Analysis.map_eq_smul_restrict_range_of_locally M.orbit ρ μ
    M.continuous_orbit.measurable ?_ T.natCard_rationalWeylGroup_pos
    (fun _ h => M.natCard_orbitFiber h)⟩
  · choose V hmem hopen hemb _ using hlocal
    have hrange : range M.orbit = ⋃ p, range (fun z : V p => M.orbit z.val) := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact mem_iUnion.mpr ⟨p, ⟨⟨p, hmem p⟩, rfl⟩⟩
      · intro h
        obtain ⟨p, s, hs⟩ := mem_iUnion.mp h
        exact ⟨s.val, hs⟩
    rw [hrange]
    exact isOpen_iUnion fun p => (hemb p).isOpen_range
  · intro p
    obtain ⟨V, hp, ho, he, hm⟩ := hlocal p
    exact ⟨V, hp, ho, he.measurableEmbedding, hm⟩

end Langlands.JacquetLanglands.DivisionWeylTorusMatch
