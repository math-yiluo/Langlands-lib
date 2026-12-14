import Langlands.Covering.KazhdanPatterson.KPDiscreteLabelSpace
import Langlands.Covering.KazhdanPatterson.KPFiniteLevelKernel
import Langlands.TraceFormula.MultiPlace.UnitaryOccurrence

/-! # Finite and infinite tests on a labelled part of the KP discrete spectrum -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.HarmonicAnalysis
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.TraceFormula.IsotypicTrace
open Langlands.UnitaryOccurrence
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
variable (jInf : InfiniteAdelicGL K r →* D.cocycle.Extension)
    (hcInf : ∀ x, Continuous fun a => kpL2RightAction ν hν (jInf a) x)

include hcInf in
theorem kpInfiniteRestriction_unitary (X : Submodule ℂ H) (hi : ∀ a, ∀ x ∈ X, π a x ∈ X) :
    IsUnitaryRepresentation ((restrictAction R X hi).comp jInf) := by
  refine ⟨Langlands.TraceFormula.MultiPlace.continuous_unitaryAction _ ?_ ?_, ?_⟩
  · exact fun a x => (kpL2RightTranslate ν hν (jInf a)).norm_map x.val
  · exact fun x => (hcInf x.val).subtype_mk _
  · exact fun a x y => (kpL2RightTranslate ν hν (jInf a)).inner_map_map x.val y.val

local notation "M" => kpLabelSpace hν ε B d t
local notation "Rₜ" => kpLabelAction hν ε B d t
local notation "τ" => MonoidHom.comp Rₜ jInf
local notation "hτ" => kpInfiniteRestriction_unitary hν jInf hcInf (M) (kpLabelSpace_invariant hν ε B d t)

variable [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]
    (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure] (g : SmoothCompactKernel K r)

/-- The selected archimedean kernel restricts to the integrated kernel of
any summand with the given label. -/
theorem kpLabelInclusion_integratedKernel {X : Submodule ℂ H} [CompleteSpace X] (h : X ∈ B)
    (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X) (ht : d X = t) :
    let J := kpLabelInclusion hν ε d t h hx ht
    integratedKernel m τ hτ g ∘L J = J ∘L integratedKernel m
      ((restrictAction R X hx.2.2.2.1).comp jInf)
      (kpInfiniteRestriction_unitary hν jInf hcInf X hx.2.2.2.1) g :=
  (kpIntegratedKernel_intertwine m _ _ g τ hτ _ (fun a x =>
    kpLabelInclusion_intertwine hν ε d t h hx ht (jInf a) x)).symm

variable {G : Type} [Group G] {S : Type} [Fintype S] {Dv : S → Type} [∀ v, Group (Dv v)]
    (j : G →* D.cocycle.Extension) (ι : ∀ v, Dv v →* G) (U : Subgroup G)
    [∀ v, TopologicalSpace (Dv v)] [∀ v, IsTopologicalGroup (Dv v)]
    [∀ v, SecondCountableTopology (Dv v)] [∀ v, MeasurableSpace (Dv v)] [∀ v, BorelSpace (Dv v)]
    (μ : ∀ v, Measure (Dv v)) [∀ v, (μ v).IsHaarMeasure]
    (hc : ∀ v x, Continuous fun a => kpL2RightAction ν hν (j (ι v a)) x)
    (f : ∀ v, SchwartzBruhat (Dv v))

local notation "ρ" => MonoidHom.comp Rₜ j
local notation "hn" => (fun b => kpLabelAction_norm hν ε B d t (j b))
local notation "hl" => (fun v => kpLabelAction_continuous hν ε B d t (j := fun a => j (ι v a)) (hc v))
local notation "T" => kpLevelTestOperator ρ ι U μ hn hl f m τ hτ g (Finset.toList (Finset.univ : Finset S))

/-- Test the finite and infinite actions on the selected subspace and extend by zero. -/
def kpLabelTestOperator : H →L[ℂ] H := kpLabelExtension hν ε B d t T

local notation "W" => kpLabelTestOperator hν ε B d t jInf hcInf m g j ι U μ hc f

variable (hU : ∀ a ∈ U, ∀ v b, Commute a (ι v b)) (hcomm : ∀ a b, Commute (jInf a) (j b))

omit [∀ v, IsTopologicalGroup (Dv v)] in
include hU hcomm in
theorem kpLabelTestOperator_range (x : H) :
    W x ∈ discretePart π ∧ W x ∈ kpGenuineL2 ν hν ε ∧ ∀ a ∈ U, π (j a) (W x) = W x := by
  have hy := kpLabelExtension_range hν ε B d t T x
  refine ⟨hy.1, hy.2, ?_⟩
  have hz := kpLevelTestOperator_fixed ρ ι U μ hn hl f m τ hτ g
    (fun a ha v b => (hU a ha v b).map ρ) (fun a b => (hcomm a b).map Rₜ)
    (Finset.toList (Finset.univ : Finset S)) ((M).orthogonalProjectionOnto x)
  exact fun a ha => congrArg Subtype.val (mem_fixedSpace.mp hz a ha)

variable [∀ v, T2Space (Dv v)] [∀ v, LocallyCompactSpace (Dv v)]
    [∀ v, TotallyDisconnectedSpace (Dv v)]

include hU in
theorem kpLabelTestOperator_traceClass
    (hd : ∀ v w, v ≠ w → ∀ a b, Commute (ι v a) (ι w b))
    (hs : ∀ V : ∀ v, OpenSubgroup (Dv v), (∀ v, IsCompact (V v : Set (Dv v))) →
      let P := kpJointLevel ι U (fun v => (V v).toSubgroup)
      let h := fun a b => (hcomm a b).map Rₜ
      ∀ φ, IsHilbertSchmidt (integratedKernel m (kpLevelAction τ ρ P h)
        (kpLevel_unitary τ ρ P h hτ) φ)) : IsTraceClass W := by
  apply kpLabelExtension_traceClass
  exact kpLevelTestOperator_traceClass ρ ι U μ hn hl f m τ hτ g
    (fun a ha v b => (hU a ha v b).map ρ) (fun a b => (hcomm a b).map Rₜ)
    (fun v w hv a b => (hd v w hv a b).map ρ) _ (by simp) hs

omit [∀ v, IsTopologicalGroup (Dv v)] [∀ v, T2Space (Dv v)] [∀ v, LocallyCompactSpace (Dv v)]
    [∀ v, TotallyDisconnectedSpace (Dv v)] in
theorem kpLabelTestOperator_weight (hB : ∀ Y ∈ B, IsIrreducibleSubrepresentation π Y)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) {X : Submodule ℂ H} [CompleteSpace X] (h : X ∈ B)
    (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X) :
    kpDiscreteTraceWeight B W X = if ht : d X = t then
      let J := kpLabelInclusion hν ε d t h hx ht
      operatorTrace (J.adjoint ∘L T ∘L J) else 0 :=
  kpDiscreteTraceWeight_label hν ε d t hB ho h hx T

end Langlands.KazhdanPatterson
