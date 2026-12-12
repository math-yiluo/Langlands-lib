import Langlands.Covering.KazhdanPatterson.KPSemisimpleDescentSlice
import Langlands.HarmonicAnalysis.Distribution.LiftedTestPushforward

/-! # The test pushforward of the lifted semisimple descent map -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function MeasureTheory Measure Set _root_.Topology
open BaseChange HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection)
open scoped ENNReal

attribute [local instance] trivialCoefficientAction

private theorem comap_comp_embedding {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {i : X → Y} {j : Y → Z} (hi : MeasurableEmbedding i) (hj : MeasurableEmbedding j)
    (μ : Measure Z) :
    (μ.comap j).comap i = μ.comap (j ∘ i) :=
  Measure.comap_comap (fun _ hs => hi.measurableSet_image.mpr hs) hj.injective
    (fun _ hs => hj.measurableSet_image.mpr hs) μ

private theorem comap_mulLeft {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) :
    μ.comap (Homeomorph.mulLeft x) = μ := by
  let e := (Homeomorph.mulLeft x).toMeasurableEquiv
  change μ.comap e = μ
  rw [← e.map_symm]
  exact map_mul_left_eq_self μ x⁻¹

private theorem comap_prodMap {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (μ : Measure Y₁) (ν : Measure Y₂) [SFinite μ] [SFinite ν] [SFinite (ν.comap g)] :
    (μ.prod ν).comap (Prod.map f g) = (μ.comap f).prod (ν.comap g) := by
  have h := hf.prodMap hg
  apply h.map_injective
  rw [h.map_comap, ← map_prod_map _ _ hf.measurable hg.measurable,
    hf.map_comap, hg.map_comap, range_prodMap, prod_restrict]

private theorem chart_on_range {C X Y : Type*}
    [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace C] [BorelSpace C] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (q : X → Y)
    {j : C → X} (hj : IsOpenEmbedding j) (hqj : IsOpenEmbedding (q ∘ j))
    (μ : Measure X) (ν : Measure Y) (hμ : ν.comap (q ∘ j) = μ.comap j) :
    IsOpenEmbedding (q ∘ (Subtype.val : range j → X)) ∧
      ν.comap (q ∘ (Subtype.val : range j → X)) = μ.comap (Subtype.val : range j → X) := by
  let e := hj.isEmbedding.toHomeomorph
  have he : j ∘ e.symm = (Subtype.val : range j → X) :=
    funext fun y => congrArg Subtype.val (e.apply_symm_apply y)
  have hcomp : (q ∘ j) ∘ e.symm = q ∘ (Subtype.val : range j → X) :=
    congrArg (q ∘ ·) he
  refine ⟨hcomp ▸ hqj.comp e.symm.isOpenEmbedding, ?_⟩
  rw [← hcomp, ← he, ← comap_comp_embedding e.symm.isOpenEmbedding.measurableEmbedding
    hqj.measurableEmbedding, hμ, comap_comp_embedding e.symm.isOpenEmbedding.measurableEmbedding
    hj.measurableEmbedding]

section LocalSplitHaar

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {π : E →* G} (D : LocalSplitData π)

private theorem exists_chartHaar :
    letI := D.topology
    letI : MeasurableSpace E := borel E
    ∀ (μ : Measure E) [μ.IsHaarMeasure], ∃ m : Measure G, m.IsHaarMeasure ∧
      ∀ x : E, m.comap (fun u : D.base => π x * u.val) =
        μ.comap (fun u : D.base => x * D.lift u) := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  intro μ _
  let i : D.base →* G := D.base.toSubgroup.subtype
  have hi : IsOpenEmbedding i := D.base.isOpen.isOpenEmbedding_subtypeVal
  have : IsTopologicalGroup D.base := inferInstanceAs (IsTopologicalGroup D.base.toSubgroup)
  have : LocallyCompactSpace D.base := D.base.isOpen.locallyCompactSpace
  have : SecondCountableTopology D.base := hi.isEmbedding.secondCountableTopology
  let m₀ : Measure G := haar
  let a := μ.comap D.lift
  let b := m₀.comap i
  have : a.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) μ D.isOpenEmbedding_lift
  have : b.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) m₀ hi
  let c := haarScalarFactor a b
  have hc : c ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure a b).ne'
  let m : Measure G := c • m₀
  have h₀ : m.comap i = a := by
    change ((c : ℝ≥0∞) • m₀).comap i = a
    rw [Measure.comap_smul]
    exact (isMulLeftInvariant_eq_smul a b).symm
  have hm : m.IsHaarMeasure := IsHaarMeasure.nnreal_smul m₀ hc
  refine ⟨m, hm, fun x => ?_⟩
  let L := Homeomorph.mulLeft x
  let l := Homeomorph.mulLeft (π x)
  change m.comap (l ∘ i) = μ.comap (L ∘ D.lift)
  rw [← comap_comp_embedding hi.measurableEmbedding l.isOpenEmbedding.measurableEmbedding,
    ← comap_comp_embedding D.isOpenEmbedding_lift.measurableEmbedding
      L.isOpenEmbedding.measurableEmbedding, comap_mulLeft, comap_mulLeft, h₀]

end LocalSplitHaar

section Descent

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {R : Type*} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]
  {σ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection σ)} {s : σ.Extension}
  (B : CoverSemisimpleSlice (F := F) σ D s)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection σ s)
local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α

/-- The lifted semisimple conjugation map admits a test pushforward for the
product of cover Haar measure and the restriction of additive slice Haar measure. -/
def HasCoverSemisimpleDescentPushforward [MeasurableSpace S] (ν : Measure S) : Prop :=
  letI := D.topology
  letI : MeasurableSpace σ.Extension := borel _
  ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure],
    ∃ P : SchwartzBruhat (σ.Extension × B.domain) →ₗ[ℂ] SchwartzBruhat σ.Extension,
      SchwartzBruhat.IsTestPushforward (μ.prod (ν.comap Subtype.val)) μ B.conjugation P

variable [CompleteSpace R] [IsUltrametricDist R] [SecondCountableTopology R]
  [LocallyCompactSpace R] [TotallyDisconnectedSpace R] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]
  [MeasurableSpace (adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s)))]
  [BorelSpace (adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s)))]

theorem coverSemisimpleDescentPushforward
    (hcount : @SecondCountableTopology σ.Extension D.topology)
    (ν : Measure S) [ν.IsAddHaarMeasure] :
    HasCoverSemisimpleDescentPushforward B ν := by
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace σ.Extension := borel σ.Extension
  let : BorelSpace σ.Extension := ⟨rfl⟩
  let := hcount
  intro μ _
  have hval : IsOpenEmbedding (Units.val : Rˣ → R) := Units.isOpenEmbedding_val
  have : T2Space Rˣ := hval.isEmbedding.t2Space
  have : LocallyCompactSpace Rˣ := hval.locallyCompactSpace
  have : TotallyDisconnectedSpace Rˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : SecondCountableTopology Rˣ := hval.isEmbedding.secondCountableTopology
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology U := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology B.domain := IsEmbedding.subtypeVal.secondCountableTopology
  have : ProperSpace S := FiniteDimensional.proper F S
  have : LocallyCompactSpace U := (isOpen_adjointConjugationDomain α).locallyCompactSpace
  have : LocallyCompactSpace B.domain := B.isOpen_domain.locallyCompactSpace
  let η := ν.comap (Subtype.val : B.domain → S)
  let η₀ := ν.comap (Subtype.val : U → S)
  have hη : IsFiniteMeasureOnCompacts η := IsFiniteMeasureOnCompacts.comap' ν
    continuous_subtype_val B.isOpen_domain.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hη₀ : IsFiniteMeasureOnCompacts η₀ := IsFiniteMeasureOnCompacts.comap' ν
    continuous_subtype_val (isOpen_adjointConjugationDomain α).isOpenEmbedding_subtypeVal.measurableEmbedding
  obtain ⟨m, hm, hchart⟩ := exists_chartHaar D μ
  obtain ⟨P₀, hP₀⟩ := semisimpleDescentPushforward α ν hval m
  let g := projection σ s
  let j := Homeomorph.mulLeft g
  let k := Homeomorph.mulLeft g⁻¹
  let t : B.domain → U := inclusion B.subset_conjugationDomain
  let i := Prod.map k t
  have ht : IsOpenEmbedding t :=
    IsOpenEmbedding.inclusion B.subset_conjugationDomain
      (B.isOpen_domain.preimage continuous_subtype_val)
  have hi : IsOpenEmbedding i := k.isOpenEmbedding.prodMap ht
  have htη : η₀.comap t = η := by
    exact comap_comp_embedding ht.measurableEmbedding
      (isOpen_adjointConjugationDomain α).isOpenEmbedding_subtypeVal.measurableEmbedding ν
  have hjm : m.comap j = m := comap_mulLeft m g
  have him : (m.prod η₀).comap i = m.prod η := by
    have : SFinite (η₀.comap t) := htη.symm ▸ (inferInstance : SFinite η)
    rw [show i = Prod.map k t from rfl, comap_prodMap k.isOpenEmbedding.measurableEmbedding
      ht.measurableEmbedding, comap_mulLeft, htη]
  have hP := embeddedTestPushforward hi j.isOpenEmbedding (m.prod η₀) m
    (adjointConjugationOnUnits α) P₀ (by rw [j.surjective.range_eq]; exact isClosed_univ)
    (by rw [hjm]; exact hP₀)
  rw [him] at hP
  let q : σ.Extension × B.domain → Rˣ × B.domain := Prod.map (projection σ) id
  have hcomm (z : σ.Extension × B.domain) :
      projection σ (B.conjugation z) = (j ∘ adjointConjugationOnUnits α ∘ i) (q z) := by
    rw [B.projection_conjugation]
    change adjointConjugationOnUnits α _ * g =
      g * adjointConjugationOnUnits α (g⁻¹ * projection σ z.1, t z.2)
    have hg : Units.map (α).toMonoidHom g = g := by
      rw [show Units.map (α).toMonoidHom g = g * g * g⁻¹ from Units.ext rfl]
      group
    simp only [adjointConjugationOnUnits, map_mul, map_inv, hg]
    group
  have hY (x : σ.Extension) :
      ∃ V : Set σ.Extension, IsClopen V ∧ x ∈ V ∧
        IsOpenEmbedding (projection σ ∘ (Subtype.val : V → σ.Extension)) ∧
        m.comap (projection σ ∘ (Subtype.val : V → σ.Extension)) = μ.comap Subtype.val := by
    let a := (Homeomorph.mulLeft x) ∘ D.lift
    let b := (Homeomorph.mulLeft (projection σ x)) ∘ (Subtype.val : D.base → Rˣ)
    have ha : IsOpenEmbedding a := (Homeomorph.mulLeft x).isOpenEmbedding.comp
      D.isOpenEmbedding_lift
    have hb : IsOpenEmbedding b := (Homeomorph.mulLeft (projection σ x)).isOpenEmbedding.comp
      D.base.isOpen.isOpenEmbedding_subtypeVal
    have hab : projection σ ∘ a = b := funext fun u => by
      change projection σ (x * D.lift u) = projection σ x * u.val
      rw [map_mul, D.projects]
    have hc : IsClopen (range a) := by
      rw [show a = (Homeomorph.mulLeft x) ∘ D.lift from rfl, range_comp]
      exact ⟨(Homeomorph.mulLeft x).isClosedMap _ D.isClopen_range_lift.isClosed,
        by rw [← range_comp]; exact ha.isOpen_range⟩
    refine ⟨range a, hc, ⟨1, by simp [a]⟩, chart_on_range (projection σ) ha ?_ μ m ?_⟩
    · rw [hab]
      exact hb
    · rw [hab]
      exact hchart x
  have hX (z : σ.Extension × B.domain) :
      ∃ W : Set (σ.Extension × B.domain), IsOpen W ∧ z ∈ W ∧
        IsOpenEmbedding (q ∘ (Subtype.val : W → σ.Extension × B.domain)) ∧
        (m.prod η).comap (q ∘ (Subtype.val : W → σ.Extension × B.domain)) =
          (μ.prod η).comap Subtype.val := by
    obtain ⟨V, hV, hzV, hv, hmeas⟩ := hY z.1
    let a := Prod.map (Subtype.val : V → σ.Extension) (id : B.domain → B.domain)
    have ha : IsOpenEmbedding a :=
      hV.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    have hqa : IsOpenEmbedding (q ∘ a) := hv.prodMap IsOpenEmbedding.id
    refine ⟨range a, ha.isOpen_range, ⟨(⟨z.1, hzV⟩, z.2), rfl⟩,
      chart_on_range q ha hqa (μ.prod η) (m.prod η) ?_⟩
    have hmid : MeasurableEmbedding (id : B.domain → B.domain) := MeasurableEmbedding.id
    have : SFinite (η.comap id) := by
      rw [show η.comap id = η from Measure.comap_id η]
      infer_instance
    rw [show q ∘ a = Prod.map (projection σ ∘ (Subtype.val : V → σ.Extension)) id from rfl,
      show a = Prod.map (Subtype.val : V → σ.Extension) id from rfl,
      comap_prodMap hv.measurableEmbedding hmid,
      comap_prodMap hV.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding hmid, hmeas]
  exact hP.exists_lift B.continuous_conjugation hcomm hX hY

end Descent

end Langlands.KazhdanPatterson
