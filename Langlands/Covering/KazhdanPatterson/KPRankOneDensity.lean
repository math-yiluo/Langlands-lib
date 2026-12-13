import Langlands.Covering.KazhdanPatterson.KPCentralPeriod
import Langlands.Covering.KazhdanPatterson.KPRankOneSquareIntegrability
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviScalarNorms
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.BaseChange.SupercuspidalCutoffCoefficient

/-! # Tempered character detection for rank-one covers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis TraceFormula
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear (scalar determinant)
open HarmonicAnalysis.Distribution (conjugationDifferenceSpan IsAntiGenuine)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

private theorem rankOne_degree_locallyConstant :
    letI := D.topology
    IsLocallyConstant (kpDeterminantOrder σ) := by
  let := D.topology
  exact (BaseChange.SupercuspidalCutoff.isLocallyConstant_detOrd.comp_continuous
    D.continuous_projection).comp Multiplicative.ofAdd

private theorem rankOne_degree_compact (hn : (n : F) ≠ 0) :
    letI := D.topology
    IsCompact ((kpDeterminantOrder σ).ker : Set σ.Extension) := by
  let := D.topology
  let T := LocalFieldData.ofInstances F
  let U := {a : Fˣ | T.normalizedAbs (a : F) = 1}
  have hU : IsCompact U := T.isCompact_normalizedAbs_eq_one_units
  have hC := (isProperMap_projection σ D hn).isCompact_preimage
    (hU.image (GeneralLinear.scalarContinuous (n := 1)).continuous)
  refine hC.of_isClosed_subset ((rankOne_degree_locallyConstant σ D).isClosed_fiber 1) ?_
  intro x hx
  exact ⟨determinant (projection σ x), (T.ord_eq_zero_iff_normalizedAbs _).mp hx,
    RankinSelberg.scalar_determinant_rankOne _⟩

private theorem rankOne_center_open (hn : (n : F) ≠ 0) :
    letI := D.topology
    IsOpen (Subgroup.center σ.Extension : Set σ.Extension) := by
  let := D.topology
  have := D.isTopologicalGroup
  let K := (determinantPowerOpenSubgroup n hn 1).comap (projection σ) D.continuous_projection
  refine Subgroup.isOpen_mono (H₁ := K.toSubgroup) ?_ K.isOpen
  intro x hx
  obtain ⟨a, ha⟩ := (mem_determinantPowerSubgroup n 1 (projection σ x)).mp hx
  apply mem_center_of_projection_eq_scalar_power σ n (fun u => Subtype.ext (show u.val ^ n = 1 from u.property)) (a := a)
  rw [← map_pow, ha, RankinSelberg.scalar_determinant_rankOne]

/-- The determinant grading and a positive central period on a rank-one cover. -/
def kpRankOneCentralPeriod (hn : (n : F) ≠ 0) :
    letI := D.topology
    CentralPeriodData σ.Extension := by
  let := D.topology
  let h := exists_kpCentralDeterminantOrder_uniformizer σ
  refine ⟨kpDeterminantOrder σ, rankOne_degree_locallyConstant σ D,
    rankOne_degree_compact σ D hn, rankOne_center_open σ D hn, h.choose, n,
    Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simp)), ?_⟩
  change (kpCentralDeterminantOrder σ h.choose).toAdd = n
  simpa only [one_mul] using h.choose_spec

/-- A good lift in rank one is central, hence detected by finite quotient characters. -/
theorem kpRankOne_goodRegularOrbitalVanishing_of_tempered (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F 1
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 1
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 1
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat σ.Extension),
      KPTemperedTraceVanishing μ f → KPGoodRegularOrbitalVanishing (projection σ) μ f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F 1
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 1
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 1
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  let : CompactSpace (σ.Extension ⧸ Subgroup.center σ.Extension) :=
    kpRankOne_compactSpace_centralQuotient σ D hn
  intro μ _ f ht y _ hg C μC _ _ ν _
  have hy : y ∈ Subgroup.center σ.Extension := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply hg x
    rw [← RankinSelberg.scalar_determinant_rankOne (projection σ x)]
    exact Matrix.GeneralLinearGroup.scalar_commute _ _
  have h := ht.eq_zero_of_centralPeriod (kpRankOneCentralPeriod σ D hn) μ f y hy
  let : MeasurableSpace (QuotientIntegration.LeftQuotient C) := borel _
  have he (q : QuotientIntegration.LeftQuotient C) :
      twistedOrbitFunction (MonoidHom.id σ.Extension) y f q = 0 := by
    induction q using Quotient.inductionOn with
    | h x =>
      change f (x⁻¹ * y * x) = 0
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp hy x, inv_mul_cancel_left, h]
  change (∫ q, twistedOrbitFunction (MonoidHom.id σ.Extension) y f q ∂ν) = 0
  simp_rw [he]
  exact integral_zero _ _

/-- The four conditions of Kazhdan density for arbitrary locally split rank-one
covers by roots of unity. -/
theorem kpRankOne_kazhdanDensity [CharZero F] [NeZero n] (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F 1
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 1
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 1
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat σ.Extension),
      IsAntiGenuine (inl σ) ε.val f →
      List.TFAE
        [(f : σ.Extension → ℂ) ∈ conjugationDifferenceSpan (fun h => IsAntiGenuine (inl σ) ε.val h),
          KPGoodRegularOrbitalVanishing (projection σ) μ f,
          ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
            (π : Representation ℂ σ.Extension W) (hπ : IsAdmissible π), π.IsIrreducible →
            (∀ (a : rootsOfUnity n F) (w : W), π (inl σ a) w = (ε.val a : ℂ) • w) →
              Character.distribution μ π hπ f = 0,
          ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
            (π : Representation ℂ σ.Extension W) (hπ : IsAdmissible π), π.IsIrreducible →
            (∀ (a : rootsOfUnity n F) (w : W), π (inl σ a) w = (ε.val a : ℂ) • w) →
            (∀ (μZ : Measure Q) [μZ.IsHaarMeasure], IsTemperedModCenter π μZ) →
              Character.distribution μ π hπ f = 0] := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F 1
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 1
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 1
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro Q μ _ f hf
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  tfae_have 1 ↔ 2 := kpMem_conjugationDifferenceSpan_iff_goodRegularOrbitalVanishing
    σ D ε Nat.one_pos hn μ f hf
  tfae_have 1 → 3 := by
    intro hspan W _ _ π hπ _ _
    exact kpCharacter_eq_zero_of_mem_conjugationDifferenceSpan σ D hn μ
      (fun t => IsAntiGenuine (inl σ) ε.val t) f hspan W π hπ
  tfae_have 3 → 4 := fun hπ W _ _ π ha hi hg _ => hπ W π ha hi hg
  tfae_have 4 → 2 := by
    intro ht
    apply kpRankOne_goodRegularOrbitalVanishing_of_tempered σ D hn μ f
    intro W _ _ π ha hi htemp
    by_contra hne
    have hc : (inl σ).range ≤ Subgroup.center σ.Extension := by
      rintro _ ⟨a, rfl⟩
      exact σ.inl_mem_center a
    exact hne (ht W π ha hi
      (genuine_of_distribution_ne_zero μ (inl σ) hc ε.val f hf π ha hi hne) htemp)
  tfae_finish

end Langlands.KazhdanPatterson
