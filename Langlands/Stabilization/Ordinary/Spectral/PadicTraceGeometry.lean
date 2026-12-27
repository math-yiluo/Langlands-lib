import Langlands.Stabilization.Local.Weighted.Statements
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Stabilization.Local.WeightedCharacters.PadicThetaProof
import Langlands.Stabilization.Local.WeightedCharacters.TraceTransferProof
import Langlands.Stabilization.Local.ConditionalComparisonProof
import Langlands.Stabilization.Local.CompactClassProof
import Langlands.Stabilization.Local.Schwartz.CuspidalVanishingProof
import Langlands.TraceFormula.Ordinary.WeightedFourier

/-! Untwisted regular orbital comparisons and the height coefficients of compact traces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 200000

open MeasureTheory Finset Filter
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.WeightedCharacters
open Langlands.TraceFormula.Ordinary.WeightedFourier
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w r i b e z j d

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

/-- A common regular geometric distribution and test map for the two
weighted orbital forms of one compact comparison. -/
structure RegularGeometry {V : Type u} [AddCommGroup V] [Module ℂ V]
    (I E : V →ₗ[ℂ] ℂ) where
  X : SourceSpace F
  M : SourceSpace F
  ambient : X.α = CategoryTheory.Iso.refl _
  levi : M.α = CategoryTheory.Iso.refl _
  trivial : X.D.ω = 1
  trivialLevi : M.D.ω = 1
  t : LocalTriplet X
  L : SourceLevi X M
  C : ComparisonInputs t L
  γ : ↥(regularGeom L)
  test : V →ₗ[ℂ] X.tests.Q
  ordinary : ∀ f, I f = C.invariant.integral γ.val (test f)
  endoscopic : ∀ f, E f = C.E.integral C.stable γ.val (test f)

namespace RegularGeometry

variable {F} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {I E : V →ₗ[ℂ] ℂ} (A : RegularGeometry F I E)

theorem comparison (h : EndoscopicWeightedIdentityRegular A.C) : E = I := by
  have he := ((sourceStabilityLaws A.M A.X).2.2 (regularGeom A.L)
    (A.C.E.integral A.C.stable)).1 A.C.invariant.integral
  ext f
  rw [A.endoscopic, A.ordinary, he.mp h A.γ.val A.γ.property]

theorem restrict (h : EndoscopicWeightedIdentity A.C) :
    EndoscopicWeightedIdentityRegular A.C := by
  have he := (sourceStabilityLaws A.M A.X).2.2
  apply ((he (regularGeom A.L) (A.C.E.integral A.C.stable)).1 A.C.invariant.integral).mpr
  intro γ hγ
  exact ((he (sourceGeom A.M) (A.C.E.integral A.C.stable)).1 A.C.invariant.integral).mp h
    γ (((sourceStabilityLaws A.M A.X).1 A.L).1 hγ)

end RegularGeometry

/-- The geometric links and the height-slice assembly on the interval of
a local trace comparison over the Weil group of the given field. -/
structure PadicTraceGeometry (H : LocalComparison.{u,v,w,0,r,i} (WeilAt F)) where
  G : H.Geometry
  model : ∀ l g, l ≤ g → ∀ a ∈ G.regular l g,
    RegularGeometry F (G.ordinary l g a) (G.endoscopic l g a)
  interval : ∀ l, PadicInterval.{u,v,w,0,r,i,b} G l
  input : ∀ l, PadicInterval.ComparisonData.{u,v,w,0,r,i,b,e,z,j,d} (interval l)
  assembly : ∀ l, (interval l).Assembly

namespace PadicTraceGeometry

variable {F} {H : LocalComparison.{u,v,w,0,r,i} (WeilAt F)} (P : PadicTraceGeometry F H)

def Regular : Prop := ∀ l g h a ha, EndoscopicWeightedIdentityRegular (P.model l g h a ha).C

theorem regular_of_full (h : ∀ l g h a ha, EndoscopicWeightedIdentity (P.model l g h a ha).C) :
    P.Regular := fun l g hl a ha => (P.model l g hl a ha).restrict (h l g hl a ha)

theorem stabilized (h : P.Regular) : P.G.Stabilized :=
  fun l g hl a ha => (P.model l g hl a ha).comparison (h l g hl a ha)

theorem theta : P.G.ThetaComparison :=
  padicTheta.2 LinkPair.comparison OrbitalChart.compactClass Schwartz.cuspidalSeparation
    P.G P.interval (fun l => ⟨P.input l⟩) (fun l => ⟨P.assembly l⟩)

theorem trace_eq (h : P.Regular) (L : TraceLine H) {s : ℂ} (hs : L.Regular s) :
    L.endoscopic s = L.ordinary s :=
  ((traceTransfer.{u,v,w,0,r,i,0}.1 H P.G P.theta (P.stabilized h)).2 L).2.2.2 s |>.2 hs

def summand (L : TraceLine H) (s : ℂ) (a : ↥H.P.upper) : ℂ :=
  H.R.compact.subtract (H.R.maps.compactInvariant (L.K' s)) (H.C.top a) ((H.C.ambient a).lift H.f)

section Heights

variable {M : Type*} [Group M] {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (ht : M →* Multiplicative E) (Z : Subgroup M)
    [MeasurableSpace (Axis ht Z)] (dξ : Measure (Axis ht Z))

/-- Transfer before taking a regular height coefficient. -/
theorem coefficient_eq (h : P.Regular) (X : Heights ht)
    (L : Axis ht Z → TraceLine H) (s : Axis ht Z → ℂ)
    (hr : ∀ᵐ ξ ∂dξ, (L ξ).Regular (s ξ))
    (hi : ∀ a, Integrable (fun ξ => summand (L ξ) (s ξ) a * phase ht Z X ξ) dξ) :
    coefficient ht Z dξ X (fun ξ => (L ξ).ordinary (s ξ)) =
      ∑ a, (H.P.G a).weight H.P.M *
        coefficient ht Z dξ X (fun ξ => summand (L ξ) (s ξ) a) := by
  unfold coefficient
  have he : (fun ξ => (L ξ).ordinary (s ξ) * phase ht Z X ξ) =ᵐ[dξ]
      fun ξ => ∑ a, (H.P.G a).weight H.P.M * (summand (L ξ) (s ξ) a * phase ht Z X ξ) := by
    filter_upwards [hr] with ξ hξ
    rw [← P.trace_eq h _ hξ, TraceLine.endoscopic, sum_mul]
    exact sum_congr rfl fun a _ => mul_assoc _ _ _
  rw [integral_congr_ae he, integral_finsetSum _ (fun a _ => (hi a).const_mul _)]
  exact sum_congr rfl fun a _ => integral_const_mul _ _

variable [MeasurableSpace E] [Module ℝ E] {I : Type*} [Fintype I]
    (μ : Measure E) (ball : Set E) (chamber : I → Set E) (ε : I → E →ₗ[ℝ] ℝ)

/-- The same equality for the chamber convention, with a separate
regularity set for each shift. -/
theorem shifted_eq (h : P.Regular) (X : Heights ht)
    (L : I → Axis ht Z → TraceLine H) (s : I → Axis ht Z → ℂ)
    (hr : ∀ i, ∀ᵐ ξ ∂dξ, (L i ξ).Regular (s i ξ))
    (hi : ∀ i a, Integrable (fun ξ => summand (L i ξ) (s i ξ) a * phase ht Z X ξ) dξ) :
    shifted ht Z dξ μ ball chamber ε X (fun i ξ => (L i ξ).ordinary (s i ξ)) =
      ∑ a, (H.P.G a).weight H.P.M *
        shifted ht Z dξ μ ball chamber ε X (fun i ξ => summand (L i ξ) (s i ξ) a) := by
  unfold shifted
  simp_rw [fun i => P.coefficient_eq ht Z dξ h X (L i) (s i) (hr i) (hi i), sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring

end Heights
end PadicTraceGeometry
end Langlands.Stabilization.Ordinary.Spectral
