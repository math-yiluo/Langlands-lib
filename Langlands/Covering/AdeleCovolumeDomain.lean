import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Global.RelativelyCompactFundamentalDomainProof
import Langlands.Global.TriangularRationalQuotientCompact
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.Global.AdelesSecondCountable
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # A relatively compact domain for covolume-one adelic integration -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Set Topology Langlands.Global NumberField
open scoped ENNReal

universe u

variable (K : Type u) [Field K] [NumberField K]

local instance : MeasurableSpace (Adeles K) := borel _
local instance : BorelSpace (Adeles K) := ⟨rfl⟩
local instance : MeasurableSpace (AdeleQuotient K) := borel _
local instance : BorelSpace (AdeleQuotient K) := ⟨rfl⟩
local instance : T2Space (Adeles K) := adeles_t2Space K
local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
local instance : IsClosed (principalAdeles K : Set (Adeles K)) := principalAdeles_isClosed K

private theorem exists_adeleCovolumeDomain :
    ∃ S : Set (Adeles K), MeasurableSet S ∧ IsCompact (closure S) ∧
      ∀ x : Adeles K, ∃! q : principalAdeles K, q.val + x ∈ S := by
  obtain ⟨D, hD, hcover⟩ := AdelicGroupPoints.exists_isCompact_algebraMap_add_mem K
  let Γ := (principalAdeles K).toSubgroup
  have : DiscreteTopology (principalAdeles K) := principalAdeles_discreteTopology K
  have hΓ : IsDiscrete (Γ : Set (Multiplicative (Adeles K))) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology (principalAdeles K)))
  let : T2Space (Multiplicative (Adeles K)) := adeles_t2Space K
  let : LocallyCompactSpace (Multiplicative (Adeles K)) := adeles_locallyCompactSpace K
  let : SecondCountableTopology (Multiplicative (Adeles K)) := adeles_secondCountableTopology K
  let : MeasurableSpace (Multiplicative (Adeles K)) := borel _
  let : BorelSpace (Multiplicative (Adeles K)) := ⟨rfl⟩
  obtain ⟨S, hS, hsc, huniq, _⟩ := LeftCosetSpace.relativelyCompactFundamentalDomain Γ hΓ
    (show Set (Multiplicative (Adeles K)) from D) hD (fun x => by
      obtain ⟨a, ha⟩ := hcover x.toAdd
      exact ⟨⟨Multiplicative.ofAdd (algebraMap K (Adeles K) a), ⟨a, rfl⟩⟩, ha⟩)
  exact ⟨S, hS, hsc, huniq⟩

/-- A Borel set with compact closure meeting each coset of the principal adeles once. -/
def adeleCovolumeDomain : Set (Adeles K) := (exists_adeleCovolumeDomain K).choose

theorem measurableSet_adeleCovolumeDomain : MeasurableSet (adeleCovolumeDomain K) :=
  (exists_adeleCovolumeDomain K).choose_spec.1

theorem isCompact_closure_adeleCovolumeDomain : IsCompact (closure (adeleCovolumeDomain K)) :=
  (exists_adeleCovolumeDomain K).choose_spec.2.1

theorem existsUnique_add_mem_adeleCovolumeDomain (x : Adeles K) :
    ∃! q : principalAdeles K, q.val + x ∈ adeleCovolumeDomain K :=
  (exists_adeleCovolumeDomain K).choose_spec.2.2 x

theorem isAddFundamentalDomain_adeleCovolumeDomain (μ : Measure (Adeles K)) :
    IsAddFundamentalDomain (principalAdeles K) (adeleCovolumeDomain K) μ :=
  IsAddFundamentalDomain.mk' (measurableSet_adeleCovolumeDomain K).nullMeasurableSet
    (existsUnique_add_mem_adeleCovolumeDomain K)

private theorem countable_principalAdeles : Countable (principalAdeles K) := by
  let := numberField_countable K
  exact Set.countable_range (Langlands.Global.diagonal K) |>.to_subtype

/-- The selected domain has volume one for any covolume-one adelic Haar measure. -/
theorem measure_adeleCovolumeDomain {μ : Measure (Adeles K)} (hμ : IsCovolumeOneAdeleHaar μ) :
    μ (adeleCovolumeDomain K) = 1 := by
  obtain ⟨hhaar, D, hD, hvol⟩ := hμ
  let := hhaar
  let := countable_principalAdeles K
  exact ((isAddFundamentalDomain_adeleCovolumeDomain K μ).measure_eq hD).trans hvol

private theorem eq_probability_addHaar {X : Type*} [AddGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (ν η : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] [ν.IsAddLeftInvariant] [η.IsAddHaarMeasure] : ν = η := by
  have h : ν = (Measure.addHaarScalarFactor ν η : ℝ≥0∞) • η := by
    simpa only [ENNReal.smul_def] using Measure.isAddInvariant_eq_smul_of_compactSpace ν η
  have hc := congrArg (fun m : Measure X => m univ) h
  simp only [measure_univ, Measure.smul_apply, smul_eq_mul, mul_one] at hc
  rw [← hc, one_smul] at h
  exact h

/-- On a fundamental domain, additive reduction preserves the covolume-one measure. -/
theorem measurePreserving_adeleQuotientMap [CompactSpace (AdeleQuotient K)]
    {μ : Measure (Adeles K)} (hμ : IsCovolumeOneAdeleHaar μ) :
    MeasurePreserving (adeleQuotientMap K) (μ.restrict (adeleCovolumeDomain K))
      (adeleQuotientHaar K) := by
  let F := adeleCovolumeDomain K
  let q := adeleQuotientMap K
  let ν := (μ.restrict F).map q
  have hq : Measurable q := q.continuous.measurable
  have hF := measurableSet_adeleCovolumeDomain K
  let := hμ.1
  let := countable_principalAdeles K
  have hfd := isAddFundamentalDomain_adeleCovolumeDomain K μ
  let : IsProbabilityMeasure (μ.restrict F) := by
    constructor
    rw [Measure.restrict_apply_univ, measure_adeleCovolumeDomain K hμ]
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((μ.restrict F).map q))
  let : ν.IsAddLeftInvariant := by
    constructor
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective (s := principalAdeles K) y
    change (ν.map (q a + ·)) = ν
    have hcomp : (q a + ·) ∘ q = q ∘ (a + ·) := by
      funext x
      exact (map_add q a x).symm
    change ((μ.restrict F).map q).map (q a + ·) = (μ.restrict F).map q
    rw [Measure.map_map (measurable_const_add _) hq, hcomp,
      ← Measure.map_map hq (measurable_const_add a)]
    let F' := (fun x => -a + x) ⁻¹' F
    have hshift : (μ.restrict F).map (a + ·) = μ.restrict F' := by
      have hm : MeasurableSet F' := (measurable_const_add _) hF
      have h := Measure.restrict_map (μ := μ) (measurable_const_add a) hm
      rw [map_add_left_eq_self] at h
      rw [h]
      congr 2
      ext x
      simp [F', ← add_assoc]
    rw [hshift]
    have hfd' : IsAddFundamentalDomain (principalAdeles K) F' μ :=
      hfd.preimage_of_equiv (quasiMeasurePreserving_add_left μ (-a)) Function.bijective_id
        (fun p x => by simp [AddSubgroup.vadd_def, add_left_comm])
    ext S hS
    rw [Measure.map_apply hq hS, Measure.map_apply hq hS,
      Measure.restrict_apply (hq hS), Measure.restrict_apply (hq hS)]
    apply hfd'.measure_set_eq hfd (hq hS)
    intro p
    ext x
    change q (p.val + x) ∈ S ↔ q x ∈ S
    have hp : q p.val = 0 := (QuotientAddGroup.eq_zero_iff p.val).2 p.property
    rw [map_add, hp, zero_add]
  let := adeleQuotientHaar_isAddHaarMeasure K
  exact ⟨hq, eq_probability_addHaar ν (adeleQuotientHaar K)⟩

local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := borel _
local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩

/-- Rectangular block quotient Haar is the pushforward of independent covolume-one entry
measures on the adelic fundamental domain. -/
theorem measurePreserving_matrixQuotientMap_entries [CompactSpace (AdeleQuotient K)]
    {μ : Measure (Adeles K)} (hμ : IsCovolumeOneAdeleHaar μ) (a b : ℕ) :
    MeasurePreserving
      (fun X : Fin a × Fin b → Adeles K => matrixQuotientMap (Matrix.of fun i j => X (i, j)))
      (Measure.pi fun _ => μ.restrict (adeleCovolumeDomain K)) (matrixQuotientHaar K a b) := by
  let η := adeleQuotientHaar K
  let : η.IsAddHaarMeasure := adeleQuotientHaar_isAddHaarMeasure K
  let m := Measure.pi (fun _ : Fin a × Fin b => η)
  let j : ((Fin a × Fin b) → AdeleQuotient K) →+ Matrix (Fin a) (Fin b) (AdeleQuotient K) :=
    { toFun := fun X => Matrix.of fun i j => X (i, j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hj : Measurable j := (show Continuous j from continuous_matrix fun i k =>
    continuous_apply (i, k)).measurable
  have hsurj : Function.Surjective j := fun X => ⟨fun p => X p.1 p.2, rfl⟩
  have hentry := measurePreserving_pi
    (fun _ : Fin a × Fin b => μ.restrict (adeleCovolumeDomain K)) (fun _ => η)
    (fun _ => measurePreserving_adeleQuotientMap K hμ)
  let : IsProbabilityMeasure (m.map j) := inferInstance
  let : (m.map j).IsAddLeftInvariant := isAddLeftInvariant_map (μ := m) j.toAddHom hj hsurj
  let := matrixQuotientHaar_isAddHaarMeasure K a b
  exact (show MeasurePreserving j m (matrixQuotientHaar K a b) from
    ⟨hj, eq_probability_addHaar (m.map j) (matrixQuotientHaar K a b)⟩).comp hentry

end Langlands.Covering.GenuineAutomorphic
