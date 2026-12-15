import Langlands.BaseChange.CyclicInductionEllipticStabilization
import Langlands.BaseChange.EllipticCentralOrbitalConversion
import Langlands.BaseChange.CyclicInductionGaloisCompatibility

/-! # Stabilization with compatible orbital measures -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Plancherel Filter _root_.Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

universe u w

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ)

local notation "G" => GeneralLinear n F

/-- Existence of compatible measures for regular semisimple orbital integrals. -/
theorem exists_regular_orbital_measures [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] (γ : G) (hγ : IsRegularSemisimple γ) :
    ∃ (μγ : Measure (glCentralizer γ)) (_ : μγ.IsHaarMeasure) (_ : μγ.IsMulRightInvariant)
      (νγ : Measure (LeftQuotient (glCentralizer γ))), IsCompatible (glCentralizer γ) μ μγ νγ := by
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have hHc := isClosed_glCentralizer γ
  have : LocallyCompactSpace (glCentralizer γ) := hHc.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer γ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μγ : Measure (glCentralizer γ) := Measure.haar
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : μγ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μγ
  have : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μ
  have : μγ.IsMulRightInvariant := ⟨fun z => by
    have heq : (· * z) = (z * ·) := funext fun s => Subtype.ext
      (commute_of_mem_glCentralizer_of_isRegularSemisimple hγ s.property z.property).eq
    rw [heq, map_mul_left_eq_self]⟩
  exact ⟨μγ, inferInstance, inferInstance, compatibleMeasureExists _ hHc μ μγ⟩

set_option maxHeartbeats 750000 in
/-- A fixed quotient Haar measure computes every elliptic orbital integral
    up to a positive mass independent of the test function. -/
theorem exists_elliptic_orbital_mass (hn : 0 < n) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    letI := centralQuotientMeasurableSpace F n
    ∃ (μQ : Measure (G ⧸ Subgroup.center G)) (_ : μQ.IsHaarMeasure),
      ∀ (γ : G), IsRegularElliptic γ → ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure]
      [μγ.IsMulRightInvariant] (νγ : Measure (LeftQuotient (glCentralizer γ))),
      IsCompatible (glCentralizer γ) μ μγ νγ → ∃ m : ℝ, 0 < m ∧
      ∀ f : SchwartzBruhat G, (m : ℂ) * orbitalIntegral γ νγ f =
        ∫ q, f (Quotient.out q * γ * (Quotient.out q)⁻¹) ∂μQ := by
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have hZc : IsClosed (Subgroup.center (GeneralLinear n F) : Set (GeneralLinear n F)) :=
    isClosed_center
  have : LocallyCompactSpace (Subgroup.center (GeneralLinear n F)) := hZc.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center (GeneralLinear n F)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μZ : Measure (Subgroup.center G) := Measure.haar
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : μZ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μZ
  have : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μ
  have : μZ.IsMulRightInvariant := ⟨fun z => by
    have heq : (· * z) = (z * ·) :=
      funext fun s => Subtype.ext (Subgroup.mem_center_iff.mp z.property s.val)
    rw [heq, map_mul_left_eq_self]⟩
  obtain ⟨νZ, hνZ⟩ := compatibleMeasureExists (Subgroup.center (GeneralLinear n F)) hZc μ μZ
  set μQ := Measure.map (Induction.quotientInversion (Subgroup.center (GeneralLinear n F))) νZ
    with hμQ
  have : μQ.IsHaarMeasure := hνZ.isHaarMeasure_map_quotientInversion
  have : μQ.IsInvInvariant := centralQuotient_isInvInvariant F n μQ
  refine ⟨μQ, inferInstance, ?_⟩
  intro γ hγ μγ _ _ νγ hνγ
  have hHc := isClosed_glCentralizer γ
  have : LocallyCompactSpace (glCentralizer γ) := hHc.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer γ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hZH := center_le_glCentralizer F n γ
  have hZHc : IsClosed (((Subgroup.center (GeneralLinear n F)).subgroupOf (glCentralizer γ) :
      Subgroup (glCentralizer γ)) : Set (glCentralizer γ)) :=
    isClosed_center.preimage continuous_subtype_val
  have : LocallyCompactSpace ((Subgroup.center (GeneralLinear n F)).subgroupOf
      (glCentralizer γ)) := hZHc.locallyCompactSpace
  have : SecondCountableTopology ((Subgroup.center (GeneralLinear n F)).subgroupOf
      (glCentralizer γ)) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH
  let ζ : Measure ((Subgroup.center (GeneralLinear n F)).subgroupOf (glCentralizer γ)) :=
    Measure.map e.symm μZ
  have : ζ.IsHaarMeasure := e.symm.isHaarMeasure_map μZ
  have : ζ.IsMulRightInvariant := isMulRightInvariant_map e.symm μZ
  have : ζ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ζ
  have : μγ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μγ
  obtain ⟨νZH, hνZH⟩ := compatibleMeasureExists
    ((Subgroup.center (GeneralLinear n F)).subgroupOf (glCentralizer γ)) hZHc μγ ζ
  have := compactSpace_centerQuotient_glCentralizer F n hn γ hγ
  have : νZH.Regular := hνZH.regular
  have hfin : νZH Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have h0 : νZH Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hνZH.nonzero
  have hη : Measure.map e ζ = μZ := by
    change Measure.map e (Measure.map e.symm μZ) = μZ
    have h1 : Measurable (e : (Subgroup.center (GeneralLinear n F)).subgroupOf
        (glCentralizer γ) → Subgroup.center (GeneralLinear n F)) := e.continuous.measurable
    have h2 : Measurable (e.symm : Subgroup.center (GeneralLinear n F) →
        (Subgroup.center (GeneralLinear n F)).subgroupOf (glCentralizer γ)) :=
      e.symm.continuous.measurable
    rw [Measure.map_map h1 h2]
    simp
  let m : ℝ := (νZH Set.univ).toReal
  have hm : 0 < m := ENNReal.toReal_pos h0 hfin
  refine ⟨m, hm, ?_⟩
  intro f
  have hI := integral_centerQuotient_eq_mass_mul_orbitalIntegral γ hZH hη hνZ hνγ hνZH hfin
    f f.continuous.measurable (fun q => f (centralConj γ q⁻¹)) (fun t => by
      simp only [← QuotientGroup.mk_inv, centralConj_mk, inv_inv])
  rw [← hI, integral_inv_eq_self (fun q => f (centralConj γ q)) μQ]
  simp only [centralConj_eq_out]

end

/-- Local stabilization with the ordinary quotient by the full centralizer. -/
def CyclicInductionOrbitalStabilization : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (g : ℕ → SchwartzBruhat (GeneralLinear n F)),
      (∀ j x, g j x ≠ 0 → IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0) →
      (∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F) V)
        (hρ : IsSquareIntegrable ρ), ρ.IsIrreducible →
        Tendsto (fun j => Character.distribution μ ρ hρ.isAdmissible (g j)) atTop (𝓝 0)) →
      ∀ γ : GeneralLinear n F, IsRegularElliptic γ → (determinantOrder F n γ).toAdd = 0 →
      ∀ j₀ : ℕ, (∀ᶠ x in 𝓝 γ, ∀ j ≥ j₀,
        ∀ (μx : Measure (glCentralizer x)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
          (νx : Measure (LeftQuotient (glCentralizer x))), IsCompatible (glCentralizer x) μ μx νx →
          orbitalIntegral x νx (g j) = orbitalIntegral x νx (g j₀)) →
      ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
        (νγ : Measure (LeftQuotient (glCentralizer γ))), IsCompatible (glCentralizer γ) μ μγ νγ →
        orbitalIntegral γ νγ (g j₀) = 0

theorem cyclicInductionOrbitalStabilization : CyclicInductionOrbitalStabilization.{u,w} := by
  intro F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ := centralQuotientMeasurableSpace F n
  intro μ _ g hg ht γ hγ hd j₀ hs μγ _ _ νγ hνγ
  obtain ⟨μQ,_,hQ⟩ := exists_elliptic_orbital_mass F n hn μ
  obtain ⟨c,hc,hc'⟩ := hQ γ hγ μγ νγ hνγ
  refine (mul_eq_zero.mp ((hc' (g j₀)).trans (cyclicInductionEllipticStabilization.{u,w}
    F n hn μ μQ g hg ht γ hγ hd j₀ ?_))).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
  filter_upwards [hs, (isOpen_regularElliptic F n).mem_nhds hγ] with x hx he
  intro j hj
  obtain ⟨μx,_,_,νx,hνx⟩ := exists_regular_orbital_measures F n μ x
    (show IsRegularElliptic x from he).isRegularSemisimple
  obtain ⟨m,_,hm⟩ := hQ x he μx νx hνx
  rw [← hm, ← hm, hx j hj μx νx hνx]

end Langlands.BaseChange
