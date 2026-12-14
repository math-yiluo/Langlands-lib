import Langlands.Covering.KazhdanPatterson.KPFiniteLevelSmoothing
import Langlands.Covering.KazhdanPatterson.KPDiscreteTestProduct

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Analysis Langlands.TraceFormula
open Langlands.HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
open Langlands.Analysis.OperatorIdeals RestrictedTensor

open NormalizedTwoCocycle.Extension (inl)

/-- The cover acts by bounded right translations on the full automorphic Hilbert space. -/
def kpL2BoundedAction : D.cocycle.Extension →* (H →L[ℂ] H) where
  toFun g := (kpL2RightTranslate ν hν g).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun x => LinearMap.congr_fun (map_one π) x
  map_mul' g h := ContinuousLinearMap.ext fun x => LinearMap.congr_fun (map_mul π g h) x

local notation "R" => kpL2BoundedAction hν
local notation "hn" => fun g x => (kpL2RightTranslate ν hν g).norm_map x

variable (ε : A →* ℂˣ) {W : Type} {J : W → Type} [∀ w, Group (J w)]
  (j : ∀ w, J w →* D.cocycle.Extension) (U : ∀ w, Set (J w))

/-- Genuine discrete vectors spherical for the specified outside translations. -/
def kpGenuineOutsideSpace : Submodule ℂ H :=
  kpJointFixedSpace R j (discretePart π ⊓ kpGenuineL2 ν hν ε) U

local notation "X" => kpGenuineOutsideSpace hν ε j U

theorem kpGenuineOutsideSpace_closed : IsClosed (X : Set H) := by
  have hd : IsClosed (discretePart π : Set H) := Submodule.isClosed_topologicalClosure _
  have he : IsClosed (kpGenuineL2 ν hν ε : Set H) := by
    change IsClosed {x : H | ∀ a : A, kpL2RightTranslate ν hν (inl D.cocycle a) x = (ε a : ℂ) • x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_eq (kpL2RightTranslate ν hν _).continuous
      (continuous_id.const_smul (ε a : ℂ))
  exact kpJointFixedSpace_closed _ _ _ _ (hd.inter he)

local instance : CompleteSpace X := (kpGenuineOutsideSpace_closed hν ε j U).completeSpace_coe

theorem kpGenuineOutsideSpace_map (g : D.cocycle.Extension)
    (hg : ∀ w, ∀ b ∈ U w, Commute g (j w b)) : ∀ x ∈ X, R g x ∈ X := by
  intro x hx
  refine ⟨⟨discretePart_invariant π hn g x hx.1.1, fun a => ?_⟩, fun w b hb => ?_⟩
  · have he := Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center a) g
    change π (inl D.cocycle a) (π g x) = (ε a : ℂ) • π g x
    rw [← Module.End.mul_apply, ← map_mul, ← he, map_mul, Module.End.mul_apply,
      hx.1.2 a, map_smul]
  · exact (DFunLike.congr_fun ((hg w b hb).symm.map R).eq x).trans
      (congrArg (R g) (hx.2 w b hb))

local notation "P" => (X).starProjection
variable {S : Type} {G : S → Type} [∀ p, Group (G p)]
  (ι : ∀ p, G p →* D.cocycle.Extension) (B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
  (ho : ∀ p g w, ∀ b ∈ U w, Commute (ι p g) (j w b))
  (hB : ∀ p g, Commute B (kpL2BoundedAction hν (ι p g)))

/-- Compress an operator to the genuine discrete outside level. -/
def kpGenuineOutsideCompression : H →L[ℂ] H := P * B * P

local notation "L" => kpGenuineOutsideCompression hν ε j U B

include ho hB in
theorem kpGenuineOutsideCompression_comm (p : S) (g : G p) (x : H) :
    L (π (ι p g) x) = π (ι p g) (L x) :=
  DFunLike.congr_fun (kpFixedCompression_comm R ι X hn
    (fun p g => kpGenuineOutsideSpace_map hν ε j U _ (ho p g)) B hB p g).eq x

variable [∀ p, TopologicalSpace (G p)] [∀ p, IsTopologicalGroup (G p)]

/-- Trace-class requirement for smoothing at each joint level in the genuine discrete spectrum. -/
def KPGenuineLevelTraceClass : Prop :=
  ∀ V : ∀ p, OpenSubgroup (G p),
    IsTraceClass (P * B * kpJointFixedProjection R ι X (fun p => V p))

variable [Fintype S] [DecidableEq S] [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
  [∀ p, SecondCountableTopology (G p)] (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
  (hc : ∀ p x, Continuous fun g => kpL2RightAction ν hν (ι p g) x)
  [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)] [∀ p, TotallyDisconnectedSpace (G p)]

include ho hB in
theorem kpGenuineOutsideCompression_tests
    (hi : ∀ p q, p ≠ q → ∀ g h, Commute (ι p g) (ι q h))
    (ht : KPGenuineLevelTraceClass hν ε j U ι B) (f : ∀ p, SchwartzBruhat (G p)) :
    let Y := kpDiscreteTestProduct hν μ ι hc L f
    IsTraceClass Y ∧ (∀ x, Y x ∈ discretePart π) ∧ (∀ x, Y x ∈ kpGenuineL2 ν hν ε) ∧
      (∀ w g, g ∈ U w → ∀ x, π (j w g) (Y x) = Y x) := by
  obtain ⟨htc, hx⟩ := kpFiniteTestProduct_fixed_traceClass R ι X hn
    (fun p g => kpGenuineOutsideSpace_map hν ε j U _ (ho p g)) B hB μ hc hi ht f
  exact ⟨htc, fun x => (hx x).1.1, fun x => (hx x).1.2, fun w g hg x => (hx x).2 w g hg⟩

end Langlands.KazhdanPatterson
