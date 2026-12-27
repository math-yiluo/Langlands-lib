import Langlands.Endoscopy.CoTempered.ComponentRationalDiagram
import Langlands.Endoscopy.CoTempered.ComponentRationalIntersection
import Langlands.Endoscopy.CoTempered.ComponentNestedCell

/-! # Rational fixed-cell cover for the opposite induction chart -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl.Rational
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Group.RelativeWeylIndexing
open Induction Geometric Support
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe u u'

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} (R : RationalRealization F L.identity.toSubgroup)
    (C : IndexTwo.TerminalData D R.chart.Roots)
    {L' : LocalGroup.{u'}} {D' : IndexTwo L'.identity.toSubgroup} (O : InductionChart D D')
    (J : Finset R.chart.Roots) [Fintype (Weyl R.chart.i)] (lift : Weyl R.chart.i → normalizer R)
    (hl : ∀ w, QuotientGroup.mk (lift w) = w)

/-- The shifted source radical acts trivially through the inducing projection. -/
def KillsRadical : Prop :=
  ∀ x ∈ unipotent R.chart.i R.chart.ν J,
    R.equiv ((shift R J lift).val * x * (shift R J lift).val⁻¹) ∈ O.p.ker.map O.P.subtype

variable (m : R.Matches C.family) (o : Opposite R O J lift) (k : KillsRadical R O J lift)

local notation "P" => parabolic R.chart.i R.chart.ν
local notation "M" => levi R.chart.i R.chart.ν
local notation "U" => unipotent R.chart.i R.chart.ν

omit [Fintype (Weyl R.chart.i)] in
include m in
theorem mem_parabolic (I : Finset R.chart.Roots) (x : R.chart.X) :
    x ∈ P I ↔ R.equiv x ∈ C.P (retainedRoots I) := by
  have hm := m.parabolic (retainedRoots I) x
  change x ∈ P (retainedRoots (retainedRoots I)) ↔ _ at hm
  rwa [retained_twice] at hm

omit [Fintype (Weyl R.chart.i)] in
include m in
theorem mem_radical (I : Finset R.chart.Roots) (x : R.chart.X) :
    x ∈ U I ↔ R.equiv x ∈ C.U (retainedRoots I) := by
  have hm := m.radical (retainedRoots I) x
  change x ∈ U (retainedRoots (retainedRoots I)) ↔ _ at hm
  rwa [retained_twice] at hm

omit [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup] in
private theorem shifted (w : Weyl R.chart.i) (z : R.chart.X) :
    (R.equiv (representative R J lift w).val)⁻¹ * R.equiv z * R.equiv (representative R J lift w).val =
      R.equiv ((shift R J lift).val * ((lift w⁻¹).val⁻¹ * z * (lift w⁻¹).val) *
        (shift R J lift).val⁻¹) := by
  dsimp only [representative, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  group

private theorem retained_anti {B : Type*} [Fintype B] [LinearOrder B] {I K : Finset B}
    (h : K ⊆ I) : retainedRoots I ⊆ retainedRoots K := compl_le_compl h

include m o k in
theorem refined (I K : Finset R.chart.Roots) (w : Weyl R.chart.i)
    (h : Target R I J K (lift w⁻¹)) :
    RefinedFace C O (retainedRoots I) (retainedRoots K) (R.equiv (representative R J lift w).val) := by
  refine ⟨retained_anti h.subset, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := R.equiv.surjective z
    exact (mem_levi R C m _ _).mp (h.levi ((mem_levi R C m _ _).mpr hz))
  · intro z hz
    obtain ⟨y, rfl⟩ := R.equiv.surjective z
    rw [shifted, ← mem_parabolic R C m, ← o]
    exact h.parabolic y ((mem_levi R C m _ _).mpr hz)
  · intro z hz hz'
    obtain ⟨y, rfl⟩ := R.equiv.surjective z
    rw [shifted]
    exact k _ ((h.radical y ((mem_levi R C m _ _).mpr hz)).mp ((mem_radical R C m _ _).mpr hz'))
  · intro z hz hz'
    obtain ⟨y, rfl⟩ := R.equiv.surjective z
    rw [shifted, ← o] at hz'
    exact (mem_parabolic R C m _ _).mp (h.stabilizer y ((mem_parabolic R C m _ _).mpr hz) hz')

include hl m o k in
theorem minimal_refined (s : Finset R.chart.Roots) (w : Weyl R.chart.i)
    (hw : w ∈ minimalReps (system R) J (retainedRoots s)) :
    RefinedFace C O s (retainedRoots (simpleImage (system R) w⁻¹
      (sourceIndex (system R) w (retainedRoots s) J))) (R.equiv (representative R J lift w).val) := by
  have ht := target R (retainedRoots s) J (lift w⁻¹) w ((mem_minimalReps _ _ _ _).mp hw) (hl _)
  have hr := refined R C O J lift m o k _ _ w ht
  rwa [retained_twice] at hr

variable [SecondCountableTopology L.identity.toSubgroup]
  (hc : ∀ s, IsClosed (C.P s : Set L.identity.toSubgroup))
  [compact : ∀ s, CompactSpace (LeftQuotient (C.P s))]
  (hp : ∀ s, Continuous (C.dec s).projection) (hu : ∀ s, IsLimitOfCompactSubgroups (C.U s))
  (hχ : IsPositiveSmooth O.χ) (hT : StableTorus R C) (hJ : J.map C.action.a.toEmbedding = J)

include hl m o k hc hp hu hχ hT hJ in
/-- Fixed Weyl indices, compatible ordering and repeated cells all follow from
rational point geometry, chart placement and the topology of the family. -/
theorem exists_cover : ∃ θ, Diagram (system R) J C.action.a θ ∧
    ∃ X, Cover C (system R) J θ O X := by
  obtain ⟨θ, ha⟩ := exists_acts R C hT
  have hd := diagram R C J θ m ha hJ
  have hb := bruhat R C O J θ lift hl m o ha hd
  refine ⟨θ, hd, hb.exists_cover hc hp hu hχ hd
    (fun w B => retainedRoots (simpleImage (system R) w⁻¹ B)) ?_⟩
  intro s _ w hw _ _
  exact minimal_refined R C O J lift hl m o k s w hw

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl.Rational
