import Langlands.Covering.KazhdanPatterson.KPCoverBorelRadicalMatrices
import Langlands.Global.EisensteinConstantTerm.UnfoldingAdelic

/-! # Covolume-one measure on the radical of the standard Borel -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.GeneralLinear Langlands.Global Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.Covering.GenuineAutomorphic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "G" => kpLinearScheme K r
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "W" => SubgroupFunctor.range (uStd ≫ pStd)
local notation "N" => AdelicSubgroupPoints.adelicPoints K G W
local notation "X" => FullUpper (Adeles K) r

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpStandardBorelRadical_affine :
    IsAffine ((family K r).U (kpBorelIndex K r)).X.left :=
  AdelicGroupPoints.isAffine_left_of_isClosedSubgroup K (uStd ≫ pStd) (by
    unfold IsClosedSubgroup
    infer_instance)

private local instance kpStandardBorelRadical_isClosed :
    IsClosed (N : Set (AdelicGroupPoints K G)) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range K G (uStd ≫ pStd)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : MeasurableSpace (X) := borel _
private local instance : BorelSpace (X) := ⟨rfl⟩

/-- The pullback from the full upper entry measure to the adelic points of the standard
Borel radical. -/
def kpStandardBorelEntryHaar (haar : Measure (Adeles K)) : Measure N :=
  Measure.map (kpStandardBorelRadicalMatrixHomeomorph K r).symm
    (patternAdeleMeasure K fullUpperPattern fullUpperTransitive haar)

/-- With a covolume-one scalar measure, the entry measure is normalized by the rational
radical lattice. -/
theorem kpStandardBorelEntryHaar_eq_normalized (haar : Measure (Adeles K))
    (hhaar : IsCovolumeOneAdeleHaar haar) :
    kpStandardBorelEntryHaar K r haar = AdelicSubgroupPoints.normalizedHaarMeasure K G W := by
  let e := kpStandardBorelRadicalMatrixHomeomorph K r
  let Γ := AdelicSubgroupPoints.rationalSubgroup K G W
  let Δ := rationalPatternSubgroup K (fullUpperPattern (r := r)) fullUpperTransitive
  let T := patternAdeleDomain K (fullUpperPattern (r := r)) fullUpperTransitive
  let ν := patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive haar
  let ν' := kpStandardBorelEntryHaar K r haar
  have : haar.IsAddHaarMeasure := hhaar.1
  have : ν.IsMulLeftInvariant := patternAdeleMeasure_isMulLeftInvariant K _ _ haar
  have : IsFiniteMeasureOnCompacts ν :=
    Measure.IsFiniteMeasureOnCompacts.map _ (unitriangularPatternHomeomorph (R := Adeles K)
      fullUpperPattern fullUpperTransitive).symm
  have hme : Measurable (e.symm : X → N) := e.symm.continuous.measurable
  have : ν'.IsMulLeftInvariant :=
    isMulLeftInvariant_map («μ» := ν) e.symm.toMulEquiv.toMulHom hme
      e.symm.surjective
  have : IsFiniteMeasureOnCompacts ν' := Measure.IsFiniteMeasureOnCompacts.map ν e.symm.toHomeomorph
  have hΓ := AdelicSubgroupPoints.isDiscrete_rationalSubgroup K G W
  have he (x : N) : e x ∈ Δ ↔ x ∈ Γ :=
    kpStandardBorelRadicalMatrixHomeomorph_mem_rational_iff K r x
  have hT : MeasurableSet T := measurableSet_patternAdeleDomain K _ _
  have huniq (x : X) : ∃! q : Δ, q.val * x ∈ T := by
    obtain ⟨a, ha, hu⟩ := existsUnique_rationalPattern_mul_mem K _ _ x
    refine ⟨⟨_, ⟨a, rfl⟩⟩, ha, ?_⟩
    rintro ⟨_, b, rfl⟩ hb
    exact Subtype.ext (congrArg (rationalPatternHom K _ _) (hu b hb))
  have hpre : MeasurableSet (e ⁻¹' T) := e.continuous.measurable hT
  have hmass : ν' (e ⁻¹' T) = 1 := by
    change Measure.map e.symm ν (e ⁻¹' T) = 1
    rw [Measure.map_apply hme hpre]
    have h : e.symm ⁻¹' (e ⁻¹' T) = T := by
      ext x
      change e (e.symm x) ∈ T ↔ x ∈ T
      rw [e.apply_symm_apply]
    rw [h]
    exact patternAdeleMeasure_domain K _ _ haar hhaar
  have hnorm := LeftCosetSpace.eq_normalizedHaar Γ hΓ ν' hpre
    (LeftCosetSpace.transversal_preimage Γ e.toMulEquiv Δ he huniq) hmass
  have hj : IsClosedSubgroup (uStd ≫ pStd) := by
    unfold IsClosedSubgroup
    infer_instance
  rw [normalizedHaarMeasure_eq_normalizedHaar (uStd ≫ pStd) hj,
    ← normalizedHaar_congr (rationalSubgroup_range_eq_latticeOf (uStd ≫ pStd) hj) hΓ]
  exact hnorm

theorem measurePreserving_kpStandardBorelRadicalMatrixHomeomorph (haar : Measure (Adeles K))
    (hhaar : IsCovolumeOneAdeleHaar haar) :
    MeasurePreserving (kpStandardBorelRadicalMatrixHomeomorph K r)
      (AdelicSubgroupPoints.normalizedHaarMeasure K G W)
      (patternAdeleMeasure K fullUpperPattern fullUpperTransitive haar) := by
  let e := kpStandardBorelRadicalMatrixHomeomorph K r
  have he : Measurable (e : N → X) := e.continuous.measurable
  have he' : Measurable (e.symm : X → N) := e.symm.continuous.measurable
  refine ⟨he, ?_⟩
  rw [← kpStandardBorelEntryHaar_eq_normalized K r haar hhaar, kpStandardBorelEntryHaar,
    Measure.map_map he he']
  rw [show (e : N → X) ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]

end Langlands.KazhdanPatterson
