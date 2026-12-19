import Langlands.Covering.KazhdanPatterson.KPLeviPowerClass
import Langlands.Covering.KazhdanPatterson.KPTraceCoverMeasure
import Langlands.Covering.KazhdanPatterson.KPTraceCoverHaar
import Langlands.Global.PrincipalAdelesDiscreteProof

/-! # Existence of the quotient data for the covered Levi -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global GeneralLinear NumberField IsDedekindDomain KTheory
open Covering.GenuineAutomorphic PowerAdaptedSection
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "G" => coveredBlock P B
local notation "N" => coveredBlockPowerSubgroup P B n
local notation "Γ" => C.coveredBlockAutomorphicSubgroup B
local notation "j" => fun i => ((G) i).subtype
local notation "Λ" => C.coveredLeviAutomorphicSubgroup B
local notation "X" => fun i => C.inRank (B.size i)

theorem nonempty_powerAdaptedSection (hr : 0 < r) (i : Fin B.length) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace ((G) i) := borel _
    letI : MeasurableSpace (LeftCosetSpace ((Γ) i)) := borel _
    Nonempty (PowerAdaptedSection ((Γ) i) ((N) i)) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let := ((X) i).topology
  let := ((X) i).group
  let := ((X) i).datum.adelicTopology
  let : MeasurableSpace ((G) i) := borel _
  have : BorelSpace ((G) i) := ⟨rfl⟩
  let : MeasurableSpace (LeftCosetSpace ((Γ) i)) := borel _
  have : BorelSpace (LeftCosetSpace ((Γ) i)) := ⟨rfl⟩
  let e := (C.fullBlockHomeomorph B X hr i).toHomeomorph
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ht, hl, hsc, -⟩ := ((X) i).tensorTopology (B.positive i).ne'
  have : T2Space ((G) i) := e.symm.isEmbedding.t2Space
  have : SecondCountableTopology ((G) i) := e.symm.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace ((G) i) := e.symm.isClosedEmbedding.locallyCompactSpace
  have hσ := DFunLike.congr_fun ((X) i).projection_comp_rationalLift
  have hΔ := (kpTrace_automorphic_topology ((X) i).datum ((X) i).levels ((X) i).proj
    ((X) i).rationalLift hσ (B.positive i).ne' (fun a => Subtype.ext a.property)).1
  have : IsClosed ((Γ) i : Set ((G) i)) := by
    rw [← C.map_fullBlockEquiv_automorphicSubgroup B X hr i]
    exact e.isClosedMap _ hΔ
  have hp := continuous_coveredBlockProjection B i
    (kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj)
  have : IsClosed (((Γ) i ⊔ (N) i : Subgroup ((G) i)) : Set ((G) i)) :=
    isClosed_blockAutomorphic_sup_power n _ _ (B.positive i)
      (coveredBlockProjection_comp_rationalLift P B C.rationalLift C.projection_comp_rationalLift i) hp
  have := adeles_t2Space K
  let : Nonempty (Fin (B.size i)) := ⟨⟨0,B.positive i⟩⟩
  have : SigmaCompactSpace ((N) i) := sigmaCompactSpace_blockPower n _ hp
    (Matrix.GeneralLinearGroup.det_surjective.comp (C.surjective_coveredBlockProjection B i))
  have : ((N) i).Normal := by unfold coveredBlockPowerSubgroup; infer_instance
  exact PowerAdaptedSection.nonempty _ _

theorem nonempty_blockQuotientMeasure (hr : 0 < r) (i : Fin B.length) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace (LeftCosetSpace ((Γ) i)) := borel _
    Nonempty (BlockQuotientMeasure ((Γ) i)) := by
  let := C.topology
  let := C.datum.adelicTopology
  let := ((X) i).topology
  let := ((X) i).datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace ((Γ) i)) := borel _
  have : BorelSpace (LeftCosetSpace ((Γ) i)) := ⟨rfl⟩
  have : BorelSpace (KPAutomorphicQuotient ((X) i).datum ((X) i).rationalLift) := ⟨rfl⟩
  let q := (C.blockQuotientHomeomorph B X hr i).toMeasurableEquiv
  obtain ⟨μ,hμ,hn,hfin⟩ := kpTraceCoverMeasure ((X) i) (B.positive i)
  refine ⟨⟨μ.map q, ?_, inferInstance, (Measure.map_ne_zero_iff q.measurable.aemeasurable).mpr hn⟩⟩
  intro y
  obtain ⟨g,rfl⟩ := (C.fullBlockEquiv B X hr i).surjective y
  have he := C.blockQuotientHomeomorph_rightTranslate B X hr i g
  apply measurePreserving_pullback q.symm (hμ g)
  intro x
  apply q.injective
  rw [q.apply_symm_apply]
  refine Eq.trans ?_ (he (q.symm x)).symm
  exact congrArg _ (q.apply_symm_apply x).symm

/-- Power-adapted sections with block measures and a compatible Levi measure. -/
def LeviQuotientData : Type :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : ∀ i, MeasurableSpace ((G) i) := fun _ => borel _
  letI : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
  letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
  Σ (s : ∀ i, PowerAdaptedSection ((Γ) i) ((N) i)) (D : ∀ i, BlockQuotientMeasure ((Γ) i)),
    {E : BlockQuotientMeasure Λ // MeasurePreserving (quotientProduct s j Λ)
      (Measure.pi fun i => (D i).ν) E.ν}

theorem nonempty_leviQuotientData (hk : 0 < B.length) : Nonempty (C.LeviQuotientData B) := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ i, MeasurableSpace ((G) i) := fun _ => borel _
  let : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  have hr := lt_of_lt_of_le hk B.length_le
  let s := fun i => Classical.choice (C.nonempty_powerAdaptedSection B hr i)
  let D := fun i => Classical.choice (C.nonempty_blockQuotientMeasure B hr i)
  obtain ⟨E,hE⟩ := C.exists_leviQuotientMeasure B hr hk s D
  exact ⟨⟨s,D,E,hE⟩⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
