import Langlands.Covering.KazhdanPatterson.KPPowerShiftMatch
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Compatible measures and composition of normalized orbital matches -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPOrbitalMatchAt

open MeasureTheory QuotientIntegration HarmonicAnalysis UnitConjugation

variable {F A B C : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B]
  [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  [Ring C] [Algebra F C] [FiniteDimensional F C] [TopologicalSpace C]
  [IsTopologicalRing C] [MeasurableSpace Cˣ] [BorelSpace Cˣ]
  {μA : Measure Aˣ} {μB : Measure Bˣ} {μC : Measure Cˣ}
  {g : SchwartzBruhat A} {f : SchwartzBruhat B} {b : SchwartzBruhat C}
  {x : B} {y : A} {z : C} {E : conjugationCentralizer x ≃ₜ* conjugationCentralizer y}
  {D : conjugationCentralizer z ≃ₜ* conjugationCentralizer x}

theorem trans (h : KPOrbitalMatchAt F μA μB g f x y E)
    (h' : KPOrbitalMatchAt F μB μC f b z x D) : KPOrbitalMatchAt F μA μC g b z y (D.trans E) := by
  intro mA hmA μH hμH hμH' νA hA hconv
  obtain ⟨mB, hmB, μJ, hμJ, hμJ', νB, hB, hpres, hcomp, h1⟩ := @h mA hmA μH hμH hμH' νA hA hconv
  obtain ⟨m, hm, μL, hμL, hμL', νC, hC, hpres', hcomp', h2⟩ := @h' mB hmB μJ hμJ hμJ' νB hcomp hB
  exact ⟨m, hm, μL, hμL, hμL', νC, hC, hpres.comp hpres', hcomp', h2.trans h1⟩

private theorem inverse_map {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    (e : G ≃ₜ* H) (μ : Measure G) : MeasurePreserving e.symm (μ.map e) μ := by
  have he : Measurable (e : G → H) := e.continuous.measurable
  have hi : Measurable (e.symm : H → G) := e.symm.continuous.measurable
  refine ⟨hi, ?_⟩
  rw [Measure.map_map hi he, show (e.symm : H → G) ∘ e = id from funext e.symm_apply_apply,
    Measure.map_id]

/-- Evaluate a match at any compatible quotient measures with matching stabilizer Haar. -/
theorem apply [LocallyCompactSpace Bˣ] [T2Space B] (h : KPOrbitalMatchAt F μA μB g f x y E)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer y))]
    [BorelSpace (LeftQuotient (conjugationCentralizer y))]
    [m : MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [hm : BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (μH : Measure (conjugationCentralizer y)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (μJ : Measure (conjugationCentralizer x)) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
    (νA : Measure (LeftQuotient (conjugationCentralizer y)))
    (νB : Measure (LeftQuotient (conjugationCentralizer x)))
    (hp : MeasurePreserving E μJ μH) (ha : IsCompatible _ μA μH νA)
    (hb : IsCompatible _ μB μJ νB) (hA : OrbitalIntegralConverges y νA)
    (hB : OrbitalIntegralConverges x νB) :
    kpLieDelta F x • orbitalDistribution x νB hB f = kpLieDelta F y • orbitalDistribution y νA hA g := by
  obtain ⟨m', hm', μ, hμ, hμ', ν, hc, hp', hb', heq⟩ := h μH νA ha hA
  have em : m' = m := hm'.measurable_eq.trans hm.measurable_eq.symm
  subst m'
  have eμ : μ = μJ := by
    have e := hp'.map_eq.trans hp.map_eq.symm
    exact (inverse_map E μ).map_eq.symm.trans ((congrArg (fun t : Measure (conjugationCentralizer y) =>
      t.map E.symm) e).trans (inverse_map E μJ).map_eq)
  subst μ
  have eν := hb'.unique (isClosed_conjugationCentralizer x) hb
  subst ν
  exact heq

/-- The normalized identity for every compatible pair of quotient measures. -/
def OnCompatible (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra F A] [FiniteDimensional F A] [Algebra F B]
    [FiniteDimensional F B] (μA : Measure Aˣ) (μB : Measure Bˣ)
    (g : SchwartzBruhat A) (f : SchwartzBruhat B) (x : B) (y : A)
    (E : conjugationCentralizer x ≃ₜ* conjugationCentralizer y) : Prop :=
  ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer y))]
      [BorelSpace (LeftQuotient (conjugationCentralizer y))]
      [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
      [BorelSpace (LeftQuotient (conjugationCentralizer x))]
      (μH : Measure (conjugationCentralizer y)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
      (μJ : Measure (conjugationCentralizer x)) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
      (νA : Measure (LeftQuotient (conjugationCentralizer y)))
      (νB : Measure (LeftQuotient (conjugationCentralizer x))),
      MeasurePreserving E μJ μH → IsCompatible _ μA μH νA → IsCompatible _ μB μJ νB →
      ∀ (hA : OrbitalIntegralConverges y νA) (hB : OrbitalIntegralConverges x νB),
      kpLieDelta F x • orbitalDistribution x νB hB f =
        kpLieDelta F y • orbitalDistribution y νA hA g

variable [CharZero F]

/-- At a regular source, checking the formula on all compatible pairs suffices. -/
theorem of_compatible [IsSemisimpleRing B] [IsModuleTopology F B] [μB.IsHaarMeasure]
    (hx : x ∈ regularSet F B)
    (h : OnCompatible F μA μB g f x y E) : KPOrbitalMatchAt F μA μB g f x y E := by
  intro _ _ μH _ _ νA ha hA
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space B := t2Space_of_finiteDimensional F B
  let : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F B
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F B
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  let : LocallyCompactSpace Bˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology Bˣ := hVal.isEmbedding.secondCountableTopology
  let : μB.IsMulRightInvariant := unitGroupUnimodularity F B μB
  let J := conjugationCentralizer x
  have hJ : IsClosed (J : Set Bˣ) := isClosed_conjugationCentralizer x
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  let : SecondCountableTopology J := inferInstanceAs (SecondCountableTopology ↥(J : Set Bˣ))
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let μJ := μH.map E.symm
  have : μJ.IsHaarMeasure := E.symm.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E.symm μH
  have hp : MeasurePreserving E μJ μH := inverse_map E.symm μH
  obtain ⟨νB, hb⟩ := compatibleMeasureExists J hJ μB μJ
  have : νB.Regular := hb.regular
  have hB := regularOrbitalConvergence (F := F) x hx νB
  exact ⟨borel _, ⟨rfl⟩, μJ, inferInstance, inferInstance, νB, hB, hp, hb, h μH μJ νA νB hp ha hb hA hB⟩

theorem iff_onCompatible [LocallyCompactSpace Bˣ] [T2Space B] [IsSemisimpleRing B]
    [IsModuleTopology F B] [μB.IsHaarMeasure] (hx : x ∈ regularSet F B) :
    KPOrbitalMatchAt F μA μB g f x y E ↔ OnCompatible F μA μB g f x y E := by
  refine ⟨fun h => ?_, of_compatible hx⟩
  intro _ _ _ _ μH _ _ μJ _ _ νA νB
  exact h.apply μH μJ νA νB

/-- Reverse a match when the other orbit is regular as well. -/
theorem symm [LocallyCompactSpace Bˣ] [T2Space B] [IsSemisimpleRing A] [IsModuleTopology F A]
    [μA.IsHaarMeasure] (h : KPOrbitalMatchAt F μA μB g f x y E) (hy : y ∈ regularSet F A) :
    KPOrbitalMatchAt F μB μA f g y x E.symm := by
  apply of_compatible hy
  intro _ _ _ _ μJ _ _ μH _ _ νB νA hp hb ha hB hA
  have hp' : MeasurePreserving E μJ μH := hp.map_eq ▸ inverse_map E.symm μH
  exact (h.apply μH μJ νA νB hp' ha hb hA hB).symm

end Langlands.KazhdanPatterson.KPOrbitalMatchAt
