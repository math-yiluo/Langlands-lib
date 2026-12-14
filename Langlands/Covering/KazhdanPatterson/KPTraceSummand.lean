import Langlands.Covering.KazhdanPatterson.KPFiniteTestRestrictionStatement
import Langlands.Covering.KazhdanPatterson.KPLabelTestOperator
import Langlands.Covering.KazhdanPatterson.KPDiscreteTestProduct

/-! # Character weights for tests on a real-labelled sum of summands -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.HarmonicAnalysis
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.TraceFormula.IsotypicTrace
open Langlands.UnitaryOccurrence Langlands.TraceFormula.RestrictedTensor
open scoped InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

section Product

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : Type} [Group G] (π : G →* (E →L[ℂ] E)) (U : Subgroup G)
  {S : Type} [Fintype S] [DecidableEq S] {Dv : S → Type} [∀ v, Group (Dv v)]
  (ι : ∀ v, Dv v →* G) [∀ v, TopologicalSpace (Dv v)] [∀ v, IsTopologicalGroup (Dv v)]
  [∀ v, SecondCountableTopology (Dv v)] [∀ v, MeasurableSpace (Dv v)] [∀ v, BorelSpace (Dv v)]
  [∀ v, T2Space (Dv v)] [∀ v, LocallyCompactSpace (Dv v)] [∀ v, TotallyDisconnectedSpace (Dv v)]
  (μ : ∀ v, Measure (Dv v)) [∀ v, (μ v).IsHaarMeasure]
  {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  (ρ : ∀ v, Representation ℂ (Dv v) (V v)) (ha : ∀ v, IsAdmissible (ρ v))

/-- The trace identity on one summand for a fixed operator `L` and scalar `z`
from the archimedean representation, with nonzero outside projection. -/
def kpSummandProductFormula (L : E →L[ℂ] E) (z : ℂ) : Prop :=
  let P := (fixedSpace π U).starProjection
  ∃ (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ v x, Continuous fun g => π (ι v g) x),
    P ≠ 0 ∧ ∀ f : ∀ v, SchwartzBruhat (Dv v),
    operatorTrace (localProd μ π ι hn hc (fun v => (ha v).1) (Finset.univ : Finset S).toList
      (fun v => Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v)) ∘L (L ∘L P)) =
      (∏ v, Character.distribution (μ v) (ρ v) (ha v) (f v)) * z

private theorem projection_commutes (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (a : G) (h : ∀ b ∈ U, Commute b a) : Commute (fixedSpace π U).starProjection (π a) := by
  have hp (c : G) (hc : ∀ b ∈ U, Commute b c) :
      ∀ x ∈ fixedSpace π U, π c x ∈ fixedSpace π U := by
    intro x hx
    exact mem_fixedSpace.mpr fun b hb => (DFunLike.congr_fun ((hc b hb).map π).eq x).trans
      (congrArg (π c) (mem_fixedSpace.mp hx b hb))
  exact ContinuousLinearMap.ext (starProjection_commute π hu _ a (hp a h)
    (hp a⁻¹ (fun b hb => (h b hb).inv_right)))

end Product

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

local notation "M" => kpLabelSpace hν ε B d t
local notation "Rₜ" => kpLabelAction hν ε B d t
local notation "τ" => MonoidHom.comp Rₜ jInf
local notation "hτ" => kpInfiniteRestriction_unitary hν jInf hcInf (M) (kpLabelSpace_invariant hν ε B d t)

variable [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]
    (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure] (g : SmoothCompactKernel K r)

variable {G : Type} [Group G] {S : Type} [Fintype S] [DecidableEq S] {Dv : S → Type} [∀ v, Group (Dv v)]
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


local notation "W" => kpLabelTestOperator hν ε B d t jInf hcInf m g j ι U μ hc f

variable [∀ v, T2Space (Dv v)] [∀ v, LocallyCompactSpace (Dv v)]
    [∀ v, TotallyDisconnectedSpace (Dv v)]
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (δ : ∀ v, Representation ℂ (Dv v) (V v)) (ha : ∀ v, IsAdmissible (δ v))

/-- The selected summand contributes its product character times `z`.
Every other label contributes zero. -/
theorem kpLabelTestOperator_distribution (hres : KPFiniteTestRestrictionStatement)
    (hU : ∀ a ∈ U, ∀ v b, Commute a (ι v b))
    (hcomm : ∀ a b, Commute (jInf a) (j b))
    (hd : ∀ v w, v ≠ w → ∀ a b, Commute (ι v a) (ι w b))
    (hB : ∀ Y ∈ B, IsIrreducibleSubrepresentation π Y)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) {X : Submodule ℂ H} [CompleteSpace X] (h : X ∈ B)
    (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    (hi : ∀ v, IsKPL2RightTranslationIsotypic ν hν (δ v) (j.comp (ι v)) X ∧ (δ v).IsIrreducible)
    (z : ℂ) :
    let RX := restrictAction R X hx.2.2.2.1
    let L := integratedKernel m (RX.comp jInf) (kpInfiniteRestriction_unitary hν jInf hcInf X hx.2.2.2.1) g
    (∀ a, Commute L (RX (j a))) → kpSummandProductFormula (RX.comp j) U ι μ δ ha L z →
    kpDiscreteTraceWeight B W X =
      (if d X = t then ∏ v, Character.distribution (μ v) (δ v) (ha v) (f v) else 0) * z := by
  intro RX L hL hp
  rw [kpLabelTestOperator_weight hν ε B d t jInf hcInf m g j ι U μ hc f hB ho h hx]
  by_cases ht : d X = t
  · rw [dite_eq_left ht, ite_eq_left ht]
    let J := kpLabelInclusion hν ε d t h hx ht
    let ψ := RX.comp j
    have hu : ∀ a x y, ⟪ψ a x, ψ a y⟫_ℂ = ⟪x, y⟫_ℂ := fun a x y =>
      (kpL2RightTranslate ν hν (j a)).inner_map_map x.val y.val
    have hs (v : S) : OccurrencesSeparate ψ (ι v) (δ v) := by
      intro A₁ A₂ he
      apply IsKPL2RightTranslationIsotypic.occurrencesSeparate hν hx.2.2.2.1 (hi v).1 A₁ A₂
      exact fun J₀ hj => he J₀ (fun a x => hj a x)
    obtain ⟨hnX, hcX, hP, htrace⟩ := hp
    have he := (hres (InfiniteAdelicGL K r) G X M (RX.comp jInf) ψ ρ hu
      (fun a => kpLabelAction_inner hν ε B d t (j a))
      (by intro a b; exact (show Commute (jInf a) (j b) from hcomm a b).map RX)
      J (kpLabelInclusion_isometry hν ε d t h hx ht)
      (fun a => kpLabelInclusion_intertwine hν ε d t h hx ht (j a)) S Dv μ ι V δ ha hnX hcX
      (fun v => (hi v).2) hs (fun v w hv a b => (hd v w hv a b).map ψ) hn hl U hP
      (fun v a => projection_commutes ψ U hu _ (fun b hb => hU b hb v a)) L
      (integratedKernel m τ hτ g) hL
      (kpLabelInclusion_integratedKernel hν ε B d t jInf hcInf m g h hx ht)).1 f
    exact (congrArg operatorTrace he).trans (htrace f)
  · rw [dite_eq_right ht, ite_eq_right ht, zero_mul]

end Langlands.KazhdanPatterson
