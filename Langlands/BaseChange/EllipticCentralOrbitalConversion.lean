import Langlands.BaseChange.EllipticCentralOrbitalFubini
import Langlands.BaseChange.SplitMatchingQuotient
import Langlands.BaseChange.EllipticTorusWindowVolume
import Langlands.BaseChange.OrbitalIntegral
import Langlands.Analysis.Local.CentralQuotientOrbitalIntegral
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof

/-!
# Central orbital averages as `χ`-weighted orbital integrals

For `G = GL_n(F)` with centre `Z`, a regular elliptic `γ`, Haar measures and a measure `νZ`
on `Z \ G` compatible with them whose image `μ̄` on `G / Z` under inversion is inversion
invariant, the central orbital average `centralOrbitalAverage χ μZ μ̄ f γ` of a continuous
compactly supported `f` is a positive multiple of
`∫_Z χ(z) O_γ(f(z ·)) dμZ(z)`, the `χ`-weighted central average of the orbital integrals of
`f` (for any compatible measure on `G_γ \ G`). The factor is the total mass of the compact
quotient `(Z ∩ G_γ) \ G_γ`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Filter HarmonicAnalysis JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula

universe u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The centre of `GL_n(F)` lies in the centralizer of every element. -/
theorem center_le_glCentralizer (γ : GeneralLinear n F) :
    Subgroup.center (GeneralLinear n F) ≤ glCentralizer γ := by
  rw [glCentralizer_eq_centralizer]
  exact Subgroup.center_le_centralizer _

/-- For `0 < n` and a regular elliptic `γ ∈ GL_n(F)`, the quotient `(Z ∩ G_γ) \ G_γ` of the centralizer by
the centre is compact. -/
theorem compactSpace_centerQuotient_glCentralizer (hn : 0 < n) (γ : GeneralLinear n F)
    (hγ : IsRegularElliptic γ) :
    CompactSpace (LeftQuotient
      ((Subgroup.center (GeneralLinear n F)).subgroupOf (glCentralizer γ))) := by
  obtain ⟨K, hK, hcover⟩ := exists_isCompact_scalar_mul_glCentralizer hn γ hγ
  refine Induction.compactSpace_leftQuotient_of_compact_representatives _ hK fun x => ?_
  obtain ⟨a, k, hk, hx⟩ := hcover x
  exact ⟨⟨GeneralLinear.scalar a, scalar_mem_glCentralizer γ a⟩, scalar_mem_center F n a, k, hk,
    Subtype.ext hx⟩

/-- **Central orbital averages as `χ`-weighted orbital integrals.** Let `0 < n`, let
`G = GL_n(F)` and `G / Z` carry their Borel σ-algebras, let `μ` be a Haar measure on `G`, `μZ`
a right-invariant Haar measure on the centre `Z`, `νZ` a measure on `Z \ G` compatible with
them whose image `μ̄` on `G / Z` under inversion is inversion invariant, `χ` a continuous
character of `Z` and `f` a continuous compactly supported function. For a regular elliptic `γ`,
a left and right invariant Haar measure `μγ` on its centralizer and a measure `νγ` on
`G_γ \ G` compatible with `μ` and `μγ`, there
is `m > 0` with `m · ∫_Z χ(z) O_γ(f(z ·)) dμZ(z) = centralOrbitalAverage χ μZ μ̄ f γ`. -/
theorem exists_mass_mul_centralOrbitalIntegral_eq (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    [μZ.IsMulRightInvariant]
    (νZ : Measure (LeftQuotient (Subgroup.center (GeneralLinear n F))))
    (hνZ : IsCompatible (Subgroup.center (GeneralLinear n F)) μ μZ νZ)
    [(Measure.map (Induction.quotientInversion
      (Subgroup.center (GeneralLinear n F))) νZ).IsInvInvariant]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ) (hχ : Continuous fun z => (χ z : ℂ))
    (f : GeneralLinear n F → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (γ : GeneralLinear n F) (hγ : IsRegularElliptic γ)
    (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer γ)))
    (hνγ : IsCompatible (glCentralizer γ) μ μγ νγ) :
    ∃ m : ℝ, 0 < m ∧
      (m : ℂ) * ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => f (z.val * x)) ∂μZ =
        centralOrbitalAverage χ μZ
          (Measure.map (Induction.quotientInversion
            (Subgroup.center (GeneralLinear n F))) νZ) f γ := by
  classical
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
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
  let μQ := Measure.map (Induction.quotientInversion (Subgroup.center (GeneralLinear n F))) νZ
  have : μQ.IsHaarMeasure := hνZ.isHaarMeasure_map_quotientInversion
  have hz : ∀ z : Subgroup.center (GeneralLinear n F),
      (m : ℂ) * orbitalIntegral γ νγ (fun x => f (z.val * x)) =
        ∫ q, f (z.val * centralConj γ q) ∂μQ := by
    intro z
    have hI := integral_centerQuotient_eq_mass_mul_orbitalIntegral γ hZH hη hνZ hνγ hνZH hfin
      (fun x => f (z.val * x)) (hf.comp (continuous_const.mul continuous_id)).measurable
      (fun q => f (z.val * centralConj γ q⁻¹)) (fun t => by
        simp only [← QuotientGroup.mk_inv, centralConj_mk, inv_inv])
    rw [← hI]
    exact integral_inv_eq_self (fun q => f (z.val * centralConj γ q)) μQ
  rw [centralOrbitalAverage_eq_integral_center F n hn χ hχ μZ μQ f hf hfc γ hγ,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [mul_left_comm, hz z]
  simp only [centralConj_eq_out]

end Langlands.BaseChange
