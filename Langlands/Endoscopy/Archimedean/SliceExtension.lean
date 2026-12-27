import Langlands.Endoscopy.Archimedean.PaleyWienerSubspace
import Langlands.Endoscopy.Archimedean.SliceBlock

/-! # Extension of twisted trace evaluations from a real parameter slice -/

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open PW
universe u v w a b c

/-- Coordinates on a block in which a single slice is a complexified real
subspace. `H` acts on the slice and its invariant polynomials lift to `W`.
The scalar function space of the block contains the invariant extensions. -/
structure SliceChart (S : TwistedSlices.{a,b}) (r : S.R) where
  n : ℕ
  coord : S.X ≃ Parameter n
  D : Submodule ℂ (Parameter n)
  domain : ∀ x, x ∈ S.domain r ↔ coord x ∈ D
  real : Set.MapsTo (realPart (n := n)) D D
  W : Type c
  [group : Group W]
  [finite : Fintype W]
  action : ReflectionAction n W
  m : ℕ
  kernel : action.OrbitKernel m
  H : Subgroup W
  stable : ∀ h ∈ H, Set.MapsTo (action.act h) D D
  lifts : action.LiftsPolynomials H D
  contains : ∀ s : ℝ, 0 < s → ∀ g, IsSlice s g → action.Invariant g → g ∘ coord ∈ S.space

attribute [instance] SliceChart.group SliceChart.finite

namespace SliceChart
variable {S : TwistedSlices.{a,b}} {r : S.R} (C : SliceChart.{a,b,c} S r)

/-- The action of the slice subgroup in subspace coordinates. -/
def move (h : C.H) : C.D →L[ℂ] C.D :=
  (C.action.act h.val).toContinuousLinearEquiv.toContinuousLinearMap.restrict
    (fun _ hx => C.stable h.val h.property hx)

/-- Parameter of the block at a subspace coordinate. -/
def point (x : C.D) : S.X := C.coord.symm x.val

end SliceChart

variable {A : Tests.{u,v}} [MeasurableSpace A.G] [BorelSpace A.G]
  {δ : A.X} {μ : Measure A.G} {ω : A.G →* ℂ}

/-- The two twisted operators at a point and its translate are intertwined
by one continuous linear equivalence for every twisted group element. -/
def SliceBlock.SimilarAt (B : SliceBlock.{u,v,w,a,b} A δ μ ω) {r : B.S.R}
    (C : SliceChart.{a,b,c} B.S r) (h : C.H) (x : C.D) : Prop :=
  ∃ (hx : C.point x ∈ B.S.domain r) (hy : C.point (C.move h x) ∈ B.S.domain r)
    (U : (B.rep (C.point x)).Space ≃L[ℂ] (B.rep (C.point (C.move h x))).Space),
    ∀ γ v, U (B.op r (C.point x) hx γ v) = B.op r (C.point (C.move h x)) hy γ (U v)

/-- Intertwiners on a set accumulating along the whole imaginary axis
suffice to extend Paley–Wiener trace evaluations at any larger radius. -/
def SliceExtensionStatement : Prop :=
  ∀ (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G] (δ : A.X)
    (μ : Measure A.G) (ω : A.G →* ℂ) (B : SliceBlock.{u,v,w,a,b} A δ μ ω)
    (r : B.S.R) (C : SliceChart.{a,b,c} B.S r),
    (∀ h : C.H, ∀ x : C.D, realPart x.val = 0 → x ∈ closure {y | B.SimilarAt C h y}) →
    ∀ (f : A.test) (t s : ℝ), 0 ≤ t → t < s →
      IsSliceOn C.D t (fun x => B.eval r (C.point x) f) →
      ∃ g, IsSlice s g ∧ C.action.Invariant g ∧ g ∘ C.coord ∈ B.S.space ∧
        ∀ x, x ∈ B.S.domain r → g (C.coord x) = B.eval r x f

end Langlands.Endoscopy.Archimedean.CompactTransfer
