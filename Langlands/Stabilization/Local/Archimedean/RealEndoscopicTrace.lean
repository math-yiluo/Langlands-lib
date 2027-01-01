import Langlands.Stabilization.Local.Archimedean.RealStableTrace
import Langlands.Stabilization.Local.Archimedean.WeylTrace
import Langlands.Stabilization.Local.Archimedean.RealWallInversion

/-! # The endoscopic trace expansion and its difference with the ordinary one -/
noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Stabilization.Local.Archimedean
universe w r k l p z x b y u a j t v

/-- A stable chart used in the endoscopic expansion, with the coordinate
change, transfer factor and transfer of the ambient test. -/
structure TraceTransfer {C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (K : CompactTranslates C) (E : Type) [MeasurableSpace E] (μ : Measure E) (A : Type) where
  M : RealLevi
  D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)
  Idx : Type w
  N : Idx → RealIntegralNode M D
  R : ∀ H, RealInvariantRows (N H)
  B : Idx → Tests.{0,0}
  S : StableSystem.{0,0,w,0,k} (fun H => (N H).tests) B W
  G : Idx
  chart : StableTraceChart N G A
  ξ : E ≃ᵐ chart.Z
  preserve : MeasurePreserving ξ μ chart.vol
  Δ : E → ℂˣ
  rows : Matching C (B G)
  transfer : C.Q →ₗ[ℂ] (B G).Q
  matching : rows.IsTransfer transfer
  compact : CompactTranslates (N G).tests
  finite : ∀ f : K.classes, transfer f.val ∈ StableTraceChart.stableClasses S compact

namespace TraceTransfer
variable {C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {K : CompactTranslates C} {E : Type} [MeasurableSpace E] {μ : Measure E} {A : Type}
  (L : TraceTransfer.{w,k} (W := W) K E μ A)

def value (f : K.classes) (y : L.chart.Z) : ℂ :=
  realStableRow L.N L.R L.S (L.chart.stableDist y) L.G (L.transfer f.val)

def pairing (a : A) (f : K.classes) : ℂ :=
  L.chart.pairing L.R L.S L.compact a ⟨L.transfer f.val, L.finite f⟩

end TraceTransfer

open Langlands.Endoscopy GeometricTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped RealStable

/-- Coordinates for the Levi inversion on a strongly regular domain. The
linear map evaluates the endoscopic weighted distribution in ordinary
Levi coordinates. Its restrictions are specified in the trace identity. -/
structure TraceInversion (A C : Tests.{0,0}) (E : Type) where
  M : MW.KSpace
  O : KOrbital.Data M
  Z : KDiagram O
  R : ∀ e i, (O i).Rows (Z.upper e).E
  X : Type
  [top : TopologicalSpace X]
  wall : WallInversionChart Z R X
  atReg : E → wall.regular
  test : A.Q → KOrbital.I O
  tr : ∀ e, KOrbital.I O →L[ℂ] (Z.upper e).SI
  matching : ∀ e, (Z.rows R e).IsTransfer (tr e).toLinearMap
  δ : E → wall.J → Dist A
  Φ : Dist A →ₗ[ℂ] Dist C

attribute [instance] TraceInversion.top

namespace RealKData.Torus.Chart
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K} {T : D.Torus Z q}
  (H : T.Chart) (K : CompactTranslates C)

def endoscopicPairing (φ : T.Aux) (f : K.classes) : ℂ :=
  ∫ x, φ.val x * T.endoscopic f.val x ∂H.μ

def epsilonPairing (h : D.AdmitsCorrection) (φ : T.Aux) (f : K.classes) : ℂ :=
  ∫ x, φ.val x * T.value (D.epsilon h f.val) x ∂H.μ

end RealKData.Torus.Chart

/-- MW IX.8.6 on a regular chart and the resulting IX.8.7 (1) for epsilon.
The pointwise transfer formula is needed only on the regular domain. -/
def RealEndoscopicTraceStatement : Prop :=
  TraceEstimatesStatement.{0,0,0,0} → TraceMatrixStatement → TraceCombinationStatement →
  AffineSpectrumStatement.{0,0,0,0,0,0,0} → AffineSeparationStatement.{0,0,0,0} →
  WeylTraceStatement → RealWallInversionStatement →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {q : D.K}
    (T : D.Torus Z q) (H : T.Chart) (K : CompactTranslates C)
    {S : AffineSpectrum.{0,0,0,0} K.classes} (U : WeylTrace S)
    (I : TraceInversion A C T.domain) (piece : I.wall.J → U.columns.Piece H.control)
    (L : ∀ i, TraceTransfer.{w,k} (W := W) K T.Space H.μ (piece i).A),
    U.columns.FiniteSupport →
    (∀ (x : T.domain) f, (D.chart q).embed (T.orb x) f =
      I.wall.gamma (I.atReg x) I.wall.one (I.test f)) →
    (∀ (x : T.domain) i f, ((L i).Δ x : ℂ)⁻¹ * I.δ x i f =
      I.wall.normalized I.tr (I.atReg x) i (I.test f)) →
    (∀ d : ∀ e, D.U e, I.Φ (D.transfer d) = ∑ e, (D.P e).invariant (D.R e) (d e)) →
    (∀ (x : T.domain) i (f : K.classes), I.Φ (I.δ x i) f.val = (L i).value f ((L i).ξ x)) →
    (∀ i, (piece i).Q = (L i).chart.control) →
    (∀ i φ x, (L i).chart.test ((piece i).change φ) ((L i).ξ x) =
      I.wall.scale * ((L i).Δ x : ℂ)⁻¹ * φ.val x) →
    (∀ i φ f, Integrable (fun y => (L i).chart.test ((piece i).change φ) y *
      (L i).value f y) (L i).chart.vol) →
    (∀ i, (piece i).Expands (fun φ => (L i).pairing ((piece i).change φ))) →
    let v := fun φ => S.average (∑ i, (piece i).out φ)
    U.Solution H.control (H.endoscopicPairing K) v ∧
    (∀ u, U.Solution H.control (H.endoscopicPairing K) u → u = v) ∧
    ∀ (h : D.AdmitsCorrection), (∀ f : K.classes, D.Realizes f.val (D.epsilon h f.val)) →
    (∀ φ : T.Aux, ∀ f : K.classes, Integrable (fun x => φ.val x * T.ordinary f.val x) H.μ) →
    ∀ u, U.Solution H.control (H.pairing K) u →
    U.Solution H.control (H.epsilonPairing K h) (v - u) ∧
    ∀ w, U.Solution H.control (H.epsilonPairing K h) w → w = v - u

end Langlands.Stabilization.Local.Archimedean
