import Langlands.Stabilization.Local.WeightedReal.CorrectedHeight
import Langlands.Stabilization.Local.WeightedReal.PolynomialLogIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Coordinates for the reduced real face integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- A compact piece of the real integral after parabolic splitting and
unipotent substitution. The maps on the parameter neighborhood include the
singular fiber. Only the height identity is restricted to regular parameters. -/
structure FaceChart (X : RealJData D R a) (p : rationalPoints M) where
  Q : faces R a
  domain : Set a
  isOpen_domain : IsOpen domain
  atZero : 0 ∈ domain
  V : Type
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  [meas : MeasurableSpace V]
  [borel : BorelSpace V]
  dx : Measure V
  [haar : dx.IsAddHaarMeasure]
  U : Set V
  K : Set V
  measurable : MeasurableSet U
  compact : IsCompact K
  bounded : U ⊆ K
  T : Type
  [top : TopologicalSpace T]
  [t2 : T2Space T]
  [countable : SecondCountableTopology T]
  [compactT : CompactSpace T]
  [measT : MeasurableSpace T]
  [borelT : BorelSpace T]
  dt : Measure T
  [finiteT : IsFiniteMeasure dt]
  point : domain → V × T → rationalPoints G
  point_cont : Continuous (Function.uncurry point)
  amplitude : domain → V × T → ℂ
  amplitude_cont : Continuous (Function.uncurry amplitude)
  representative : domain → V → rationalPoints G
  I : Type
  [fintype : Fintype I]
  F : I → Type
  [normF : ∀ i, NormedAddCommGroup (F i)]
  [spaceF : ∀ i, NormedSpace ℝ (F i)]
  d : ℕ
  W : domain → ∀ i, V → F i
  continuous_W : ∀ i, Continuous fun t : domain × V => W t.1 i t.2
  polynomial : ∀ H i, PolynomialOnLines d (W H i)
  nonzero : ∀ H i, ∃ x, W H i x ≠ 0
  coefficient : Finset E → I → a
  heights : ∀ H : domain, H.val ∈ regularHeights ((restrictedRoots a R).erase 0) →
    ∀ x ∈ U, (∀ i, W H i x ≠ 0) → ∃ z : a, ∀ S ∈ parabolics (leviRoots R Q.val) a,
      z + X.correctedHeight p H.val (representative H x) (Q.val ∪ S) =
        ∑ i, Real.log ‖W H i x‖ • coefficient S i

attribute [instance] FaceChart.norm FaceChart.space FaceChart.finite FaceChart.meas FaceChart.borel
  FaceChart.haar FaceChart.top FaceChart.t2 FaceChart.countable FaceChart.compactT FaceChart.measT
  FaceChart.borelT FaceChart.finiteT FaceChart.fintype FaceChart.normF FaceChart.spaceF

namespace FaceChart

variable {X : RealJData D R a} {p : rationalPoints M} (C : FaceChart X p)

/-- Product of the restricted additive Haar measure and the auxiliary measure. -/
def measure : Measure (C.V × C.T) := (C.dx.restrict C.U).prod C.dt

/-- Argument of the test function in the limiting integral. -/
def limitPoint : C.V × C.T → rationalPoints G := C.point ⟨0, C.atZero⟩

/-- Density of the regular chart integral before insertion of the test function. -/
def density (H : C.domain) (u : C.V × C.T) : ℂ :=
  X.arthurFaceWeight p H.val C.Q.val (C.representative H u.1) * C.amplitude H u

/-- The contribution of this piece to the perturbation formula. Outside the
neighborhood we use zero, which has no effect on the regular limit at zero. -/
def integral (f : rationalPoints G → ℂ) (H : a) : ℂ :=
  if h : H ∈ C.domain then
    ∫ u, C.density ⟨H, h⟩ u * f (C.point ⟨H, h⟩ u) ∂C.measure
  else 0

#check integral

end FaceChart

end Langlands.Stabilization.Local.WeightedReal
