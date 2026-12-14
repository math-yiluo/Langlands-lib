import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceSum
import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorStatement
import Langlands.Representation.Unitary.DiscretePartCriteria

/-! # Cutting the discrete spectrum by level and a real label -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.UnitaryOccurrence Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (inl)
open scoped InnerProductSpace Classical

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : Type*} [Group G] (π : G →* (E →L[ℂ] E)) (U : Subgroup G)
  (B : Set (Submodule ℂ E)) (p : Submodule ℂ E → Prop)

/-- The closed sum of the level-fixed spaces of the selected summands. -/
def kpSelectedLevel : Submodule ℂ E :=
  (⨆ X ∈ B, ⨆ (_ : p X), X ⊓ fixedSpace π U).topologicalClosure

instance kpSelectedLevel.completeSpace : CompleteSpace (kpSelectedLevel π U B p) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
/-- Orthogonal output projection onto the selected level. -/
def kpSelectedProjection : E →L[ℂ] E := (kpSelectedLevel π U B p).starProjection

theorem kpSelectedProjection_mem (x : E) :
    kpSelectedProjection π U B p x ∈ kpSelectedLevel π U B p :=
  (kpSelectedLevel π U B p).starProjection_apply_mem x


omit [CompleteSpace E] in
theorem kpSelectedLevel_le {M : Submodule ℂ E} (hc : IsClosed (M : Set E))
    (h : ∀ X ∈ B, p X → X ⊓ fixedSpace π U ≤ M) : kpSelectedLevel π U B p ≤ M :=
  Submodule.topologicalClosure_minimal _
    (iSup_le fun X => iSup_le fun hX => iSup_le fun hp => h X hX hp) hc

variable {B} {X : Submodule ℂ E} [CompleteSpace X]

theorem kpSelectedLevel_projection (ho : B.Pairwise (fun X Y => X ⟂ Y)) (h : X ∈ B)
    (hi : ∀ g, ∀ x ∈ X, π g x ∈ X) (x : X) :
    (kpSelectedLevel π U B p).starProjection x.val =
      if p X then ((fixedSpace (restrictAction π X hi) U).starProjection x : X).val else 0 := by
  let P := fixedSpace (restrictAction π X hi) U
  let y : X := P.starProjection x
  split
  next hp =>
    have hy : y.val ∈ fixedSpace π U := mem_fixedSpace.mpr fun g hg =>
      congrArg Subtype.val (mem_fixedSpace.mp (P.starProjection_apply_mem x) g hg)
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · have hle : X ⊓ fixedSpace π U ≤ kpSelectedLevel π U B p := by
        unfold kpSelectedLevel
        exact le_trans (le_iSup_of_le X (le_iSup_of_le h (le_iSup (fun _ : p X => X ⊓ fixedSpace π U) hp)))
          (Submodule.le_topologicalClosure _)
      exact hle ⟨y.property, hy⟩
    · have hle : kpSelectedLevel π U B p ≤ (ℂ ∙ (x.val - y.val))ᗮ := by
        apply kpSelectedLevel_le _ _ _ _ (Submodule.isClosed_orthogonal _)
        intro Z hz _ z hZ
        apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        by_cases he : Z = X
        · subst Z
          have hzP : (⟨z, hZ.1⟩ : X) ∈ P := mem_fixedSpace.mpr fun g hg =>
            Subtype.ext (mem_fixedSpace.mp hZ.2 g hg)
          exact (Submodule.mem_orthogonal _ _).mp (P.sub_starProjection_mem_orthogonal x) _ hzP
        · exact (Submodule.mem_orthogonal _ _).mp
            ((ho hz h he).ge (X.sub_mem x.property y.property)) z hZ.1
      exact (Submodule.mem_orthogonal _ _).mpr fun z hz =>
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hz)
  next hp =>
    apply Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _)
    rw [sub_zero]
    have hle : kpSelectedLevel π U B p ≤ Xᗮ := by
      apply kpSelectedLevel_le _ _ _ _ X.isClosed_orthogonal
      intro Z hz hpz
      exact inf_le_of_left_le (ho hz h (fun he => hp (he ▸ hpz))).le
    exact (Submodule.isOrtho_iff_le.mpr hle).ge x.property

/-- Projecting the output of an arbitrary bounded operator gives the expected
level projection on its diagonal block, or zero on an omitted summand. -/
theorem kpSelectedLevel_compression (ho : B.Pairwise (fun X Y => X ⟂ Y)) (h : X ∈ B)
    (hi : ∀ g, ∀ x ∈ X, π g x ∈ X) (T : E →L[ℂ] E) :
    X.orthogonalProjectionOnto ∘L ((kpSelectedLevel π U B p).starProjection ∘L T) ∘L X.subtypeL =
      if p X then (fixedSpace (restrictAction π X hi) U).starProjection ∘L
        (X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL) else 0 := by
  ext1 x
  apply ext_inner_left ℂ
  intro z
  simp only [ContinuousLinearMap.comp_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← Submodule.inner_starProjection_left_eq_right, kpSelectedLevel_projection π U p ho h hi]
  split
  · rw [ContinuousLinearMap.comp_apply, ← Submodule.inner_starProjection_left_eq_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  · simp

end Projection

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
  (ε : A →* ℂˣ) {G : Type} [Group G] (j : G →* D.cocycle.Extension) (U : Subgroup G)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
local notation "R" => kpL2RightOperator ν hν

variable (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ) (T : (Lp ℂ 2 ν) →L[ℂ] (Lp ℂ 2 ν))
set_option Elab.async false
set_option maxHeartbeats 1300000

/-- Apply the ambient test and project its output to the genuine discrete
spectrum with the specified level and label. -/
def kpDiscreteTest : H →L[ℂ] H :=
  kpSelectedProjection (E := H) (G := G) ((kpL2RightOperator ν hν).comp j) U B (fun X =>
    IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ d X = t) ∘L T

theorem kpDiscreteTest_range (x : H) :
    let y := kpDiscreteTest hν ε j U B d t T x
    y ∈ discretePart π ∧ y ∈ kpGenuineL2 ν hν ε ∧ ∀ g ∈ U, π (j g) y = y := by
  let p := fun X => IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ d X = t
  have hy := kpSelectedProjection_mem (E := H) (G := G) ((R).comp j) U B p (T x)
  have hc : IsClosed (kpGenuineL2 ν hν ε : Set H) := by
    change IsClosed {z : H | ∀ a : A, kpL2RightTranslate ν hν (inl D.cocycle a) z = (ε a : ℂ) • z}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_eq (kpL2RightTranslate ν hν _).continuous
      (continuous_id.const_smul (ε a : ℂ))
  have hd : IsClosed (discretePart π : Set H) := Submodule.isClosed_topologicalClosure _
  exact ⟨kpSelectedLevel_le _ _ _ p hd (fun _ _ hp => inf_le_of_left_le
      (le_discretePart π hp.1.2)) hy,
    kpSelectedLevel_le _ _ _ p hc (fun _ _ hp => inf_le_of_left_le hp.1.1) hy,
    mem_fixedSpace.mp (kpSelectedLevel_le _ _ _ p (isClosed_fixedSpace ((kpL2RightOperator ν hν).comp j) U)
      (fun _ _ _ => inf_le_right) hy)⟩

variable {B} {X : Submodule ℂ (Lp ℂ 2 ν)} [CompleteSpace X]

/-- Compute the genuine diagonal weight after the label and level cut. -/
theorem kpDiscreteTraceWeight_test (hB : ∀ Y ∈ B, IsIrreducibleSubrepresentation π Y)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) (h : X ∈ B)
    (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X) :
    kpDiscreteTraceWeight B (kpDiscreteTest hν ε j U B d t T) X =
      if d X = t then operatorTrace
        ((fixedSpace ((restrictAction R X hx.2.2.2.1).comp j) U).starProjection ∘L
          (X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL)) else 0 := by
  rw [kpDiscreteTraceWeight_eq hB _ h]
  unfold kpDiscreteTest kpSelectedProjection
  rw [kpSelectedLevel_compression (E := H) (G := G) ((kpL2RightOperator ν hν).comp j) U _ ho h (fun g => hx.2.2.2.1 (j g))]
  simp only [hx, true_and]
  split
  · rfl
  · exact operatorTrace_zero

end Langlands.KazhdanPatterson
