import Langlands.Covering.KazhdanPatterson.KPDiscreteTestWeight
import Langlands.Analysis.TraceClassIdealProof

/-! # The right action on a fixed part of the genuine discrete spectrum -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.UnitaryOccurrence Langlands.TraceFormula.IsotypicTrace
open scoped InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
  (ε : A →* ℂˣ)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
local notation "R" => kpL2RightOperator ν hν

variable (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)

/-- The closed sum of genuine discrete summands with label `t`. -/
def kpLabelSpace : Submodule ℂ H :=
  (sSup {X ∈ B | IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ d X = t}).topologicalClosure

local notation "M" => kpLabelSpace hν ε B d t

instance kpLabelSpace.completeSpace : CompleteSpace M :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem kpLabelSpace_invariant : ∀ g, ∀ x ∈ M, π g x ∈ M :=
  topologicalClosure_sSup_invariant π (fun g x => (kpL2RightTranslate ν hν g).norm_map x)
    _ (fun _ hx => hx.2.1.2.2.2.1)

/-- Right translations on the selected Hilbert space. -/
def kpLabelAction : D.cocycle.Extension →* (M →L[ℂ] M) :=
  restrictAction R (M) (kpLabelSpace_invariant hν ε B d t)

local notation "Rₜ" => kpLabelAction hν ε B d t

theorem kpLabelAction_norm (g : D.cocycle.Extension) (x : M) : ‖Rₜ g x‖ = ‖x‖ :=
  (kpL2RightTranslate ν hν g).norm_map _

theorem kpLabelAction_inner (g : D.cocycle.Extension) (x y : M) :
    ⟪Rₜ g x, Rₜ g y⟫_ℂ = ⟪x, y⟫_ℂ := (kpL2RightTranslate ν hν g).inner_map_map _ _

theorem kpLabelAction_continuous {Z : Type*} [TopologicalSpace Z] {j : Z → D.cocycle.Extension}
    (hc : ∀ x, Continuous fun z => π (j z) x) (x : M) : Continuous fun z => Rₜ (j z) x :=
  (hc x.val).subtype_mk _

/-- Extend an operator on a single label by zero on the orthogonal complement. -/
def kpLabelExtension (T : M →L[ℂ] M) : H →L[ℂ] H :=
  ((M).subtypeL ∘L T) ∘L (M).orthogonalProjectionOnto

theorem kpLabelExtension_traceClass {T : M →L[ℂ] M} (hT : IsTraceClass T) :
    IsTraceClass (kpLabelExtension hν ε B d t T) := isTraceClass_sandwich _ _ _ hT

theorem kpLabelExtension_range (T : M →L[ℂ] M) (x : H) :
    let y := kpLabelExtension hν ε B d t T x
    y ∈ discretePart π ∧ y ∈ kpGenuineL2 ν hν ε := by
  have h : (M) ≤ discretePart π ⊓ kpGenuineL2 ν hν ε := by
    have hc : IsClosed (kpGenuineL2 ν hν ε : Set H) := by
      change IsClosed {z : H | ∀ a : A, kpL2RightTranslate ν hν
        (NormalizedTwoCocycle.Extension.inl D.cocycle a) z = (ε a : ℂ) • z}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_eq (kpL2RightTranslate ν hν _).continuous
        (continuous_id.const_smul (ε a : ℂ))
    exact Submodule.topologicalClosure_minimal _ (sSup_le fun X hX =>
      le_inf (le_discretePart π hX.2.1.2) hX.2.1.1) ((Submodule.isClosed_topologicalClosure _).inter hc)
  exact h (T ((M).orthogonalProjectionOnto x)).property

variable {B} {X : Submodule ℂ (Lp ℂ 2 ν)} [CompleteSpace X]

/-- The canonical inclusion of a selected summand. -/
def kpLabelInclusion (h : X ∈ B) (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    (ht : d X = t) : X →L[ℂ] M :=
  X.subtypeL.codRestrict (M) fun x =>
    Submodule.le_topologicalClosure _ ((le_sSup (s := {Y ∈ B |
      IsKPDiscreteAutomorphicRepresentation ν hν ε Y ∧ d Y = t}) ⟨h, hx, ht⟩) x.property)

local notation "J" => kpLabelInclusion hν ε d t

theorem kpLabelInclusion_isometry (h : X ∈ B) (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    (ht : d X = t) : (J h hx ht).adjoint ∘L J h hx ht = 1 := by
  ext1 x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

omit [CompleteSpace X] in
theorem kpLabelInclusion_intertwine (h : X ∈ B) (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    (ht : d X = t) (g : D.cocycle.Extension) (x : X) :
    J h hx ht (restrictAction R X hx.2.2.2.1 g x) = Rₜ g (J h hx ht x) := rfl

theorem kpDiscreteTraceWeight_label (hB : ∀ Y ∈ B, IsIrreducibleSubrepresentation π Y)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) (h : X ∈ B)
    (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X) (T : M →L[ℂ] M) :
    kpDiscreteTraceWeight B (kpLabelExtension hν ε B d t T) X =
      if ht : d X = t then operatorTrace ((J h hx ht).adjoint ∘L T ∘L J h hx ht) else 0 := by
  rw [kpDiscreteTraceWeight_eq hB _ h]
  split
  next ht =>
    congr 1
    ext1 x
    have hj : (M).orthogonalProjectionOnto x.val = J h hx ht x :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (J h hx ht x)
    apply ext_inner_left ℂ
    intro y
    simp only [kpLabelExtension, ContinuousLinearMap.comp_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ContinuousLinearMap.adjoint_inner_right]
    change ⟪y.val, (T ((M).orthogonalProjectionOnto x.val)).val⟫_ℂ = _
    rw [hj]
    rfl
  next ht =>
    have hp : (M) ≤ Xᗮ := by
      refine Submodule.topologicalClosure_minimal _ (sSup_le fun Y hy => ?_) X.isClosed_orthogonal
      exact (ho hy.1 h (fun he => ht (he ▸ hy.2.2))).le
    have hz : X.orthogonalProjectionOnto ∘L kpLabelExtension hν ε B d t T ∘L X.subtypeL = 0 := by
      ext1 x
      simp only [ContinuousLinearMap.comp_apply, zero_apply,
        Submodule.orthogonalProjectionOnto_eq_zero_iff]
      apply hp
      exact (T ((M).orthogonalProjectionOnto x.val)).property
    rw [hz, operatorTrace_zero]

end Langlands.KazhdanPatterson
