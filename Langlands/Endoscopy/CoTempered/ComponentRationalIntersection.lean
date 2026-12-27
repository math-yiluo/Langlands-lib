import Langlands.Endoscopy.CoTempered.ComponentRationalBruhat
import Langlands.Representation.Aubert.General.RationalPointSourceGeometry
import Langlands.Representation.Aubert.General.RationalGeometricStabilizerProjection
import Langlands.Representation.Aubert.General.RationalInductionStagesGeometry
import Langlands.Representation.Aubert.General.GeometricIntersectionTransport
import Langlands.Group.RelativeWeylSimpleInjective

/-! # Standard refinements at ordinary minimal Weyl representatives -/

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl.Rational
open Langlands.Endoscopy.Classification
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Group.RelativeWeylIndexing
universe u v

section Index
variable {B : Type u} [Fintype B] [LinearOrder B] {W : Type v} [Group W]
    {Mx : CoxeterMatrix B} (cs : CoxeterSystem Mx W)

/-- Source index used by the alternating sum, with the equality decision
of the order of the terminal family. -/
def sourceIndex (w : W) (I J : Finset B) := simpleImage cs w I ∩ J

private theorem mem_sourceIndex (w : W) (I J : Finset B) (j : B) :
    j ∈ sourceIndex cs w I J ↔ (∃ i ∈ I, w * cs.simple i * w⁻¹ = cs.simple j) ∧ j ∈ J := by
  simp only [sourceIndex, simpleImage, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
    true_and]

omit [LinearOrder B] in
private theorem mem_image (w : W) (I : Finset B) (j : B) :
    j ∈ simpleImage cs w I ↔ ∃ i ∈ I, w * cs.simple i * w⁻¹ = cs.simple j := by
  simp only [simpleImage, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Recover the target Levi index using just the source index and the Weyl element. -/
theorem image_back (w : W) (I J : Finset B) :
    simpleImage cs w⁻¹ (sourceIndex cs w I J) = sourceIndex cs w⁻¹ J I := by
  ext i
  rw [mem_image, mem_sourceIndex]
  constructor
  · rintro ⟨j, hj, he⟩
    obtain ⟨⟨k, hk, hkj⟩, hj'⟩ := (mem_sourceIndex _ _ _ _ _).mp hj
    have hi : k = i := by
      apply simple_reflection_injective cs
      rw [← he, ← hkj, inv_inv]
      group
    exact ⟨⟨j, hj', he⟩, hi ▸ hk⟩
  · rintro ⟨⟨j, hj, he⟩, hi⟩
    refine ⟨j, (mem_sourceIndex _ _ _ _ _).mpr ⟨⟨i, hi, ?_⟩, hj⟩, he⟩
    rw [← he, inv_inv]
    group
end Index

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}}
    (R : RationalRealization F L.identity.toSubgroup)
    (I J K : Finset R.chart.Roots) (n : normalizer R)

local notation "P" => parabolic R.chart.i R.chart.ν
local notation "M" => levi R.chart.i R.chart.ν
local notation "U" => unipotent R.chart.i R.chart.ν

/-- Rational target intersections in retained-root coordinates, including
containment of the full stabilizer in the refined parabolic. -/
structure Target : Prop where
  subset : K ⊆ I
  levi : M K ≤ M I
  parabolic : ∀ z ∈ M I, z ∈ P K ↔ n.val⁻¹ * z * n.val ∈ P J
  radical : ∀ z ∈ M I, z ∈ U K ↔ n.val⁻¹ * z * n.val ∈ U J
  stabilizer : ∀ z ∈ P I, n.val⁻¹ * z * n.val ∈ P J → z ∈ P K

private theorem restricted {A : Type*} [Group A] (D B E : Subgroup A) (a : A)
    (h : (geometricTargetIntersection D B a).subgroupOf D = E.subgroupOf D) :
    ∀ z ∈ D, z ∈ E ↔ a⁻¹ * z * a ∈ B := by
  intro z hz
  change (⟨z, hz⟩ : D) ∈ E.subgroupOf D ↔ _
  rw [← h]
  exact (mem_geometricTargetIntersection D B a z).trans (and_iff_right hz)

private theorem stabilizer_le (hKI : K ⊆ I)
    (hP : ∀ z ∈ M I, z ∈ P K ↔ n.val⁻¹ * z * n.val ∈ P J) :
    ∀ z ∈ P I, n.val⁻¹ * z * n.val ∈ P J → z ∈ P K := by
  intro z hz hj
  let d := isSemidirectDecomposition_of_standardCocharacterStatement R.chart.i R.chart.ν
    standardCocharacter R.chart.reductive R.chart.maximal R.chart.generic I
  let p : P I := ⟨z, hz⟩
  have hq := projection_mem_conjugate_parabolic R.chart.i R.chart.ν standardCocharacter
    R.chart.reductive R.chart.maximal R.chart.generic
    (canonicalPointNormalizerComparison R.chart.reductive R.chart.i R.chart.maximal)
    I J d n p (Subgroup.mem_map_equiv.mpr hj)
  have hm := (hP _ (d.projection p).property).mpr (Subgroup.mem_map_equiv.mp hq)
  have hu := unipotent_le_of_subset R.chart.i R.chart.ν standardLeviIntersection
    R.chart.reductive R.chart.maximal R.chart.generic K I hKI (d.projection_inv_mul_mem p)
  simpa only [mul_inv_cancel_left] using (P K).mul_mem hm
    (unipotent_le_parabolic R.chart.i R.chart.ν K hu)

theorem target (w : Weyl R.chart.i) (hw : IsMinimal (system R) J I w)
    (hn : QuotientGroup.mk n = w⁻¹) :
    Target R I J (simpleImage (system R) w⁻¹ (sourceIndex (system R) w I J)) n := by
  have hs := pointSourceIntersectionIdentities R.chart.i R.chart.ν
    (canonicalPointNormalizerComparison R.chart.reductive R.chart.i R.chart.maximal)
    (canonicalPointCentralizerComparison R.chart.reductive R.chart.i R.chart.maximal)
    (system R) standardCocharacter R.chart.reductive R.chart.maximal R.chart.generic
    standardLeviIntersection
    (canonicalRootLengthComparison R.chart.reductive R.chart.i R.chart.maximal R.chart.ν R.chart.generic)
    (canonicalPositiveSimpleReflectionComparison R.chart.reductive R.chart.i R.chart.maximal
      R.chart.ν R.chart.generic)
  obtain ⟨hM, hP, hU⟩ := pointTargetIntersectionIdentities R.chart.i R.chart.ν (system R) hs
    I J w⁻¹ (isMinimal_inv _ hw) n hn
  rw [image_back, show sourceIndex (system R) w⁻¹ J I = simpleImage (system R) w⁻¹ J ∩ I by
    ext j; simp only [sourceIndex, Finset.mem_inter]]
  have hsub : simpleImage (system R) w⁻¹ J ∩ I ⊆ I := Finset.inter_subset_right
  have hp := restricted _ _ _ _ hP
  refine ⟨hsub, ?_, hp, restricted _ _ _ _ hU, stabilizer_le R I J _ n hsub hp⟩
  rw [← hM]
  exact inf_le_left

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl.Rational
