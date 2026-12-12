import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.BaseChange.SplitMatchingOrbit
import Langlands.Group.OpenHomLeftQuotient
import Langlands.HarmonicAnalysis.Distribution.ConjugationSpan
import Langlands.TraceFormula.PiOrbitalProductFormula

/-! # Invariant distributions for Kazhdan–Patterson orbital integrals and characters -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function MeasureTheory _root_.Topology HarmonicAnalysis
open Distribution (conjugationDifferenceSpan conjugationHomeomorph)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open JacquetLanglands (IsRegularSemisimple)
open TraceFormula (twistedCentralizer twistedCentralizer_id twistedOrbitFunction
  twistedOrbitFunction_mk orbitalIntegral orbitalIntegralLinear)
open QuotientIntegration (LeftQuotient leftQuotientMap leftQuotient_isOpenQuotientMap rightTranslate
  rightTranslate_mk leftQuotientHomeomorphOfOpenHom leftQuotientHomeomorphOfOpenHom_mk)

attribute [local instance] Langlands.trivialCoefficientAction

/-- At a good element, the centralizer is the preimage of the downstairs centralizer. -/
theorem goodCoverTwistedCentralizer_eq_comap {E G : Type*} [Group E] [Group G]
    (p : E →* G) (γ : E) (hγ : IsGoodCoverElement p γ) :
    twistedCentralizer (MonoidHom.id E) γ =
      (twistedCentralizer (MonoidHom.id G) (p γ)).comap p := by
  ext x
  simp only [twistedCentralizer_id, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
  change Commute x γ ↔ Commute (p x) (p γ)
  exact ⟨fun hx => hx.map p, hγ x⟩

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

/-- A compactly supported test function gives an integrable orbit function at a good regular
semisimple element for every quotient measure finite on compact sets. -/
theorem kpGoodRegularOrbitFunction_integrable (γ : σ.Extension)
    (hreg : IsRegularSemisimple (projection σ γ))
    (hgood : IsGoodCoverElement (projection σ) γ) :
    letI := D.topology
    letI : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)) := borel _
    haveI : BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)) := ⟨rfl⟩
    ∀ (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)))
      [IsFiniteMeasureOnCompacts ν] (f : SchwartzBruhat σ.Extension),
      Integrable (twistedOrbitFunction (MonoidHom.id _) γ f) ν := by
  let _ := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  let C := twistedCentralizer (MonoidHom.id σ.Extension) γ
  let C₀ := BaseChange.glCentralizer (projection σ γ)
  let _ : MeasurableSpace (LeftQuotient C) := borel _
  have : BorelSpace (LeftQuotient C) := ⟨rfl⟩
  intro ν hν f
  let e : LeftQuotient C ≃ₜ LeftQuotient C₀ :=
    leftQuotientHomeomorphOfOpenHom (projection σ) C C₀
      (goodCoverTwistedCentralizer_eq_comap (projection σ) γ hgood)
      D.continuous_projection D.isOpenMap_projection (fun y => by
        obtain ⟨x, rfl⟩ := projection_surjective σ y
        exact ⟨x, by simp⟩)
  let b := BaseChange.regularOrbitMap (projection σ γ) ∘ e
  let φ := twistedOrbitFunction (MonoidHom.id σ.Extension) γ (f : σ.Extension → ℂ)
  have hφ : Continuous φ := by
    apply (leftQuotient_isOpenQuotientMap C).isQuotientMap.continuous_iff.mpr
    change Continuous (fun x : σ.Extension => f (x⁻¹ * γ * x))
    exact f.locallyConstant.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hb : ∀ x : σ.Extension, b (leftQuotientMap C x) = projection σ (x⁻¹ * γ * x) := by
    intro x
    simp only [b, e, comp_apply, leftQuotientHomeomorphOfOpenHom_mk, map_mul, map_inv]
    rfl
  have hbEmbedding := (BaseChange.regularOrbitMap_isClosedEmbedding (projection σ γ) hreg).comp
    e.isClosedEmbedding
  have : T2Space (LeftQuotient C) := hbEmbedding.isEmbedding.t2Space
  have hK : IsCompact (b ⁻¹' (projection σ '' tsupport (f : σ.Extension → ℂ))) :=
    hbEmbedding.isProperMap.isCompact_preimage (f.hasCompactSupport.image D.continuous_projection)
  have hs : support φ ⊆ b ⁻¹' (projection σ '' tsupport (f : σ.Extension → ℂ)) := by
    intro q hq
    induction q using Quotient.inductionOn with
    | h x =>
      change f (x⁻¹ * γ * x) ≠ 0 at hq
      exact ⟨x⁻¹ * γ * x, subset_tsupport _ hq, (hb x).symm⟩
  exact hφ.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure (closure_minimal hs hK.isClosed))

/-- The orbital integral at a good regular semisimple element as a distribution on the cover. -/
def kpGoodRegularOrbitalDistribution (γ : σ.Extension)
    (hreg : IsRegularSemisimple (projection σ γ))
    (hgood : IsGoodCoverElement (projection σ) γ) :
    letI := D.topology
    letI : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)) := borel _
    ∀ (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)))
      [IsFiniteMeasureOnCompacts ν], Distribution σ.Extension := by
  letI := D.topology
  letI : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)) := borel _
  intro ν hν
  exact orbitalIntegralLinear γ ν (kpGoodRegularOrbitFunction_integrable σ D γ hreg hgood ν)

/-- A right invariant quotient measure makes the orbital distribution conjugation invariant. -/
theorem kpGoodRegularOrbitalDistribution_isConjugationInvariant (γ : σ.Extension)
    (hreg : IsRegularSemisimple (projection σ γ))
    (hgood : IsGoodCoverElement (projection σ) γ) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)) := borel _
    ∀ (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)))
      [IsFiniteMeasureOnCompacts ν],
      (∀ a, MeasurePreserving (rightTranslate (twistedCentralizer (MonoidHom.id _) γ) a) ν ν) →
      Distribution.IsConjugationInvariant (kpGoodRegularOrbitalDistribution σ D γ hreg hgood ν) := by
  let _ := D.topology
  have := D.isTopologicalGroup
  let C := twistedCentralizer (MonoidHom.id σ.Extension) γ
  let _ : MeasurableSpace (LeftQuotient C) := borel _
  have : BorelSpace (LeftQuotient C) := ⟨rfl⟩
  intro ν hν hright
  rw [Distribution.isConjugationInvariant_iff]
  intro a f
  let φ := twistedOrbitFunction (MonoidHom.id σ.Extension) γ (f : σ.Extension → ℂ)
  change (∫ q, twistedOrbitFunction (MonoidHom.id σ.Extension) γ
    (⇑(Hecke.TestFunction.pullback (conjugationHomeomorph a) f)) q ∂ν) = ∫ q, φ q ∂ν
  calc
    _ = ∫ q, φ (rightTranslate C a⁻¹ q) ∂ν := by
      apply integral_congr_ae
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h x =>
        change f (a * (x⁻¹ * γ * x) * a⁻¹) = f ((x * a⁻¹)⁻¹ * γ * (x * a⁻¹))
        rw [mul_inv_rev, inv_inv]
        simp only [mul_assoc]
    _ = _ := (hright a⁻¹).integral_comp'
      (f := (rightTranslate C a⁻¹).toMeasurableEquiv) φ

/-- Condition 1 of the density theorem implies condition 2. -/
theorem kpGoodRegularOrbitalIntegral_eq_zero_of_mem_conjugationDifferenceSpan
    (γ : σ.Extension) (hreg : IsRegularSemisimple (projection σ γ))
    (hgood : IsGoodCoverElement (projection σ) γ) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)) := borel _
    ∀ (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)))
      [IsFiniteMeasureOnCompacts ν],
      (∀ a, MeasurePreserving (rightTranslate (twistedCentralizer (MonoidHom.id _) γ) a) ν ν) →
      ∀ (P : SchwartzBruhat σ.Extension → Prop) (f : SchwartzBruhat σ.Extension),
        (f : σ.Extension → ℂ) ∈ conjugationDifferenceSpan P → orbitalIntegral γ ν f = 0 := by
  let _ := D.topology
  have := D.isTopologicalGroup
  let _ : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) γ)) := borel _
  intro ν hν hright P f hf
  exact (Distribution.mem_conjugationDifferenceSpan_iff P f).mp hf
    (kpGoodRegularOrbitalDistribution σ D γ hreg hgood ν)
    (fun h y _ => (Distribution.isConjugationInvariant_iff _).mp
      (kpGoodRegularOrbitalDistribution_isConjugationInvariant σ D γ hreg hgood ν hright) y⁻¹ h)

/-- Condition 1 of the density theorem implies character vanishing for all admissible
representations, hence conditions 3 and 4. -/
theorem kpCharacter_eq_zero_of_mem_conjugationDifferenceSpan [NeZero n] (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (P : SchwartzBruhat σ.Extension → Prop)
      (f : SchwartzBruhat σ.Extension),
      (f : σ.Extension → ℂ) ∈ conjugationDifferenceSpan P →
      ∀ (W : Type*) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ σ.Extension W) (hπ : IsAdmissible π),
        Character.distribution μ π hπ f = 0 := by
  let _ := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let _ : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ hμ P f hf W _ _ π hπ
  have : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  have : μ.IsMulRightInvariant :=
    ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one (kpCover_modularCharacter σ D hn) μ
  exact (Distribution.mem_conjugationDifferenceSpan_iff P f).mp hf (Character.distribution μ π hπ)
    (fun h y _ => (Distribution.isConjugationInvariant_iff _).mp
      (Character.distribution_isConjugationInvariant μ π hπ) y⁻¹ h)

end Langlands.KazhdanPatterson
