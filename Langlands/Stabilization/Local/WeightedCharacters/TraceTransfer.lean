import Langlands.Stabilization.Local.WeightedCharacters.EndoscopicComparison
import Langlands.Stabilization.Local.WeightedCharacters.CompactSpectral

/-! # Transfer of the compact trace in the geometric induction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter Classical Finset
open scoped _root_.Topology

universe u v w k r i a

/-- The original and endoscopic comparisons for one bottom Levi and one compact
orbital class. `t` represents the unique translate over the bottom Levi. -/
structure LocalComparison (W : Type k) [Group W] [TopologicalSpace W] where
  T : Type
  [comm : CommGroup T]
  Λ : Type w
  [order : PartialOrder Λ]
  [finite : Fintype Λ]
  [top : OrderTop Λ]
  A : Λ → Tests.{u,v}
  B : Λ → Tests.{u,v}
  D : CharacterMaps A B
  θ : ∀ l, CompactSystem.Row A (B l).Q
  recθ : ∀ l, D.compact.Recursion (D.phi l) (θ l)
  f : (A ⊤).Q
  P : Translates W T Λ
  Ω : Type i
  [auxOrder : PartialOrder Ω]
  [auxFinite : Fintype Ω]
  R : Spectrum.{u,v,k,r,i} W Ω
  C : ComparisonMaps P R (A := A) (B := B)
  m : Λ
  t : ↥(P.lower m)
  unique : ∀ t', t' = t
  datum : P.L m t = P.M

attribute [instance] LocalComparison.comm LocalComparison.order LocalComparison.finite
  LocalComparison.top LocalComparison.auxOrder LocalComparison.auxFinite

variable {W : Type k} [Group W] [TopologicalSpace W]
    (H : LocalComparison.{u,v,w,k,r,i} W)

namespace LocalComparison

def x (l : H.Λ) := H.θ l ⊤ H.f

def base := H.C.mid H.m H.t

def transfer := (H.R.ordinary.proj H.base).comp (H.C.levi H.m H.t).lift

/-- The matching row calculation for compact theta in VIII–IX. -/
def Matches (l : H.Λ) (t : ↥(H.P.lower l)) : Prop :=
  let rows := (H.C.levi l t).rows
  rows.Determines ∧ ∀ j : rows.regular,
    (H.R.SB (H.C.mid l t)).eval j.val
      (H.R.ordinary.proj (H.C.mid l t) (H.C.thetaE H.f l t)) =
    Finsupp.linearCombination ℂ (H.B l).eval (rows.coeff j) (H.x l)

/-- Weighted orbital integrals on the Levi intervals, in the same Haar frames.
`regular l g` selects the source orbital indices regular for `g`. -/
structure Geometry where
  regular : ∀ l : H.Λ, H.Λ → Set (H.B l).Index
  ordinary : ∀ l g : H.Λ, (H.B l).Index → (H.A g).Q →ₗ[ℂ] ℂ
  endoscopic : ∀ l g : H.Λ, (H.B l).Index → (H.A g).Q →ₗ[ℂ] ℂ

variable {H} (G : H.Geometry)

def Geometry.Stabilized : Prop :=
  ∀ l g, l ≤ g → ∀ j ∈ G.regular l g, G.endoscopic l g j = G.ordinary l g j

/-- The conditional compact theta comparison of VIII.3.8, VIII.4.3 and IX.6.11,
used for the Levi pairs of this interval. -/
def Geometry.ThetaComparison : Prop :=
  G.Stabilized → ∀ l t, H.Matches l t

end LocalComparison

/-- Restrict spectral parameters to a complex line, with real arguments
parametrizing unitary twists. `τ` is the stable trace at the inducing datum. -/
structure TraceLine where
  η : ∀ l, CompactSystem.Row H.R.A (H.R.B l).Q
  recη : ∀ l, H.R.maps.compact.Recursion (H.R.maps.phi l) (η l)
  stable : ∀ s, H.R.compact.stableTheta (H.R.ordinary.proj H.base) (η H.base)
    (H.C.top s) ((H.C.ambient s).lift H.f) =
      H.R.ordinary.proj H.base (H.C.input H.f H.m H.t s)
  τ : ℝ → (H.R.SB H.base).Q →ₗ[ℂ] ℂ
  K : ℂ → ∀ g, (H.A g).Test →ₗ[ℂ] ℂ
  K' : ℂ → ∀ g, (H.R.A g).Test →ₗ[ℂ] ℂ
  mero : ∀ g f, Meromorphic (fun z => K z g f)
  mero' : ∀ g f, Meromorphic (fun z => K' z g f)
  tempered : ∀ (y : ℝ) g, K y g = ((τ y).comp H.transfer).comp (H.D.phi H.m g)
  tempered' : ∀ (y : ℝ) g, K' y g = ((τ y).comp (H.R.ordinary.proj H.base)).comp
    (H.R.maps.phi H.base g)

namespace TraceLine

variable {H} (L : TraceLine H)

def ordinary (z : ℂ) := H.D.compactInvariant (L.K z) ⊤ H.f

def endoscopic (z : ℂ) := ∑ s, (H.P.G s).weight H.P.M *
  H.R.compact.subtract (H.R.maps.compactInvariant (L.K' z)) (H.C.top s) ((H.C.ambient s).lift H.f)

def Regular (z : ℂ) : Prop := ContinuousAt L.ordinary z ∧ ContinuousAt L.endoscopic z

end TraceLine

/-- One height coefficient after reduction to a tempered inducing trace. -/
structure TraceContour (W : Type k) [Group W] [TopologicalSpace W] where
  H : LocalComparison.{u,v,w,k,r,i} W
  G : H.Geometry
  comparison : G.ThetaComparison
  U : Type a
  [measurable : MeasurableSpace U]
  μ : Measure U
  e : U → ℂ
  L : U → TraceLine H
  z : U → ℂ
  regular : ∀ y, (L y).Regular (z y)

attribute [instance] TraceContour.measurable

namespace TraceContour

variable (Q : TraceContour.{u,v,w,k,r,i,a} W)

def ordinary := contourCoefficient Q.μ Q.e (fun y => (Q.L y).ordinary (Q.z y))

def endoscopic := contourCoefficient Q.μ Q.e (fun y => (Q.L y).endoscopic (Q.z y))

end TraceContour

/-- MW X.4.5(i), p. 1196, formula (1). Transfer of the tempered trace,
continuation at regular parameters, and the height coefficients. -/
def TraceTransferStatement : Prop :=
  ∀ {W : Type k} [Group W] [TopologicalSpace W],
    (∀ (H : LocalComparison.{u,v,w,k,r,i} W) (G : H.Geometry),
      G.ThetaComparison → G.Stabilized →
      (∀ l t, H.R.ordinary.proj (H.C.mid l t) (H.C.thetaE H.f l t) =
        H.R.ordinary.proj (H.C.mid l t) ((H.C.levi l t).lift (H.x l))) ∧
      ∀ L : TraceLine H, (∀ y : ℝ, L.endoscopic y = L.τ y (H.transfer (H.x H.m)) ∧
        L.ordinary y = L.τ y (H.transfer (H.x H.m))) ∧
        Meromorphic L.endoscopic ∧ Meromorphic L.ordinary ∧
        ∀ z, L.endoscopic =ᶠ[𝓝[≠] z] L.ordinary ∧ (L.Regular z → L.endoscopic z = L.ordinary z)) ∧
    ∀ Q : TraceContour.{u,v,w,k,r,i,a} W, Q.G.Stabilized → Q.endoscopic = Q.ordinary

end Langlands.Stabilization.Local.WeightedCharacters
