import Langlands.Stabilization.Local.TwistedRecursion

/-! # The measured generators and the compact row on geometric distributions -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open TraceFormula.Local MeasureTheory HarmonicAnalysis QuotientIntegration
open Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M}

namespace PointPerturbation
variable {i : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} i p)

/-- Map on the neutral point centralizer induced by the Levi embedding. -/
def transport (x : neutralPoints A.C.i) : A.D.stabilizer A.C :=
  ⟨(A.D.A.parabolic A.D.A.base).chart.i x.val, ⟨x.val, x.property, rfl⟩⟩

def density (f : M.tests.Test) : LeftQuotient (neutralPoints A.C.i) → ℂ :=
  weightedOrbit (rationalTwist M.α) p
    (schemeCentralizer M.G M.α p A.C.Z A.C.i A.C.represents).2.1 M.D.ω
    (show SchwartzBruhat (rationalPoints M.G) from f)

/-- The unweighted distribution of the bottom Levi, with its own discriminant. -/
def orbital (m : OrbitMeasure M.D.dg (neutralPoints A.C.i)) (f : M.tests.Test) : ℂ :=
  sqrtDiscriminant M.α A.jordan.s * ∫ q, A.density f q ∂m.ν

end PointPerturbation

/-- A common normalization of a point in every row. The kernel condition is
the descent of the ordinary orbital integral, including at singular points. -/
structure PointMeasures (D : PointFamily.{w} L) where
  reference : N
  m : ∀ p g, OrbitMeasure M.D.dg (neutralPoints (D.A p g).C.i)
  transport : ∀ p g, MeasurePreserving (D.A p g).transport (m p g).dh (D.A p g).measure.dh
  integrable : ∀ p g f, Integrable ((D.A p g).density f) (m p g).ν
  kernel : ∀ p g f, f ∈ M.tests.kernel → (D.A p g).orbital (m p g) f = 0
  coherent : ∀ p g f, (D.A p g).orbital (m p g) f =
    (D.A p reference).orbital (m p reference) f

def pointOrbit (M : SourceSpace F) (p : rationalPoints M.G) :=
  Set.range (fun x => (rationalTwist M.α).conj x p)

namespace PointMeasures
variable {D : PointFamily.{w} L} (P : PointMeasures D)

def generator (p : rationalPoints M.G) : sourceGeom M :=
  if h : ∃ d : sourceGeom M, ∀ f, d.val (M.tests.classOf f) =
    (D.A p P.reference).orbital (P.m p P.reference) f then h.choose else 0

def combine := Finsupp.linearCombination ℂ P.generator

/-- The generation and relation inputs to the extension of II.1.5. -/
def Presentation : Prop :=
  (∀ d O, Carried (M := M) d O → d ∈ Submodule.span ℂ (P.generator '' closure O)) ∧
  ∀ g, LinearMap.ker P.combine ≤
    LinearMap.ker (Finsupp.linearCombination ℂ (fun p => D.form p g))

def coefficients : sourceGeom M →ₗ[ℂ] (rationalPoints M.G →₀ ℂ) :=
  if h : LinearMap.range P.combine = ⊤ then
    (P.combine.exists_rightInverse_of_surjective h).choose else 0

/-- Extend the modified weighted integrals using finite presentations. -/
def weighted (g : N) : sourceGeom M →ₗ[ℂ] ((G g).tests.Test →ₗ[ℂ] ℂ) :=
  (Finsupp.linearCombination ℂ (fun p => D.form p g)).comp P.coefficients

/-- Apply the compact recursion with values in the dual of the geometric space. -/
def compact (S : CompactSystem (fun g => (G g).tests)) (g : N) :
    sourceGeom M →ₗ[ℂ] Module.Dual ℂ (G g).tests.Q :=
  (S.compactTheta (fun l => (P.weighted l).flip) g).flip

end PointMeasures

def TwistedGeometricStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D),
    (∀ p, Carried (M := M) (P.generator p) (pointOrbit M p) ∧
      ∀ g f, (P.generator p).val (M.tests.classOf f) = (D.A p g).orbital (P.m p g) f) ∧
    (P.Presentation → ∀ (S : CompactSystem (fun g => (G g).tests)), PointLaws D S →
      (∀ g u, P.weighted g (P.combine u) =
        Finsupp.linearCombination ℂ (fun p => D.form p g) u) ∧
      (∀ p g, P.compact S g (P.generator p) = D.row S p g) ∧
      (∀ T : ∀ g, sourceGeom M →ₗ[ℂ] Module.Dual ℂ (G g).tests.Q,
        (∀ p g, T g (P.generator p) = D.row S p g) → T = P.compact S) ∧
      (∀ d, S.Recursion (fun g => P.weighted g d) (fun g => P.compact S g d)) ∧
      (∀ g x, ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
        ∀ d O, Carried (M := M) d O →
          Disjoint O (saturation (Conjugators (rationalTwist M.α)) Ω) →
          P.compact S g d x = 0) ∧
      ∀ g (b : HeightImage (G g).α → ℂ) c d O, Carried (M := M) d O →
        (∀ p ∈ closure O, b (imageHeight L p g) = c) →
        ∀ f, P.compact S g d ((G g).tests.classOf ((twistedHeight (G g).α).compactCut b f)) =
          c * P.compact S g d ((G g).tests.classOf f))

end Langlands.Stabilization.Local.Twisted
