import Langlands.Stabilization.Local.TwistedSingular
import Langlands.Stabilization.Local.Weighted.HeightRecursion

/-! # The compact recursion with the modified measured point integral -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis GMFamily CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M}

/-- Point data at all intermediate Levis with the same bottom twisted space. -/
structure PointFamily (L : ∀ g, SourceLevi (G g) M) where
  A : ∀ (p : rationalPoints M.G) g, PointPerturbation.{w} (L g) p
  Q : ∀ p g, ArthurCorrection (A p g).jordan (A p g).R (A p g).a
  converges : ∀ p g, (A p g).Converges (Q p g)

namespace PointFamily
variable (D : PointFamily.{w} L)

def value (p : rationalPoints M.G) (g : N) (f : (G g).tests.Test) : ℂ :=
  (D.A p g).modifiedValue (D.Q p g) f

/-- Linearize the measured point integral by its uniqueness on all tests. -/
def form (p : rationalPoints M.G) (g : N) : (G g).tests.Test →ₗ[ℂ] ℂ :=
  if h : ∃ J : (G g).tests.Test →ₗ[ℂ] ℂ, ∀ f, J f = D.value p g f then h.choose else 0

def row (S : CompactSystem (fun g => (G g).tests)) (p : rationalPoints M.G) :=
  S.compactTheta (D.form p)

end PointFamily

def imageHeight (L : ∀ g, SourceLevi (G g) M) (p : rationalPoints M.G) (g : N) :=
  (twistedHeight (G g).α).height ((L g).L.chart.j p)

/-- Conjugation identities on the original tests and compatibility of the
compact maps with multiplication by functions of ambient height. -/
structure PointLaws (D : PointFamily.{w} L) (S : CompactSystem (fun g => (G g).tests)) where
  Y : N → Type
  δ : ∀ g, Y g → Module.End ℂ (G g).tests.Test
  q : ∀ g, Y g → ∀ k, (G g).tests.Test →ₗ[ℂ] (G k).tests.Test
  density : Density (A := fun g => (G g).tests) δ
  conjugation : ∀ g y f,
    (∀ p, D.value p g (δ g y f) =
      ∑ k ∈ Finset.univ.filter (· < g), D.value p k (q g y k f)) ∧
    ∀ l, l < g → S.cφ l g (δ g y f) =
      ∑ k ∈ Finset.univ.filter (· < g), S.cφ l k (q g y k f)
  project : ∀ l g, HeightImage (G l).α → HeightImage (G g).α
  heights : ∀ l g, l < g → ∀ p, project l g (imageHeight L p l) = imageHeight L p g
  cut : ∀ l g, l < g → ∀ f b u, (G l).tests.classOf u = S.cφ l g f →
    S.cφ l g ((twistedHeight (G g).α).compactCut b f) =
      (G l).tests.classOf ((twistedHeight (G l).α).compactCut (b ∘ project l g) u)

def TwistedRecursionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} (D : PointFamily.{w} L)
    (S : CompactSystem (fun g => (G g).tests)) (H : PointLaws D S),
    (∀ p g f, D.form p g f = D.value p g f) ∧
    (∀ p, S.Recursion (D.form p) (D.row S p) ∧
      (∀ R, S.Recursion (D.form p) R → R = D.row S p) ∧
      (∀ g y f, D.row S p g ((G g).tests.classOf (H.δ g y f)) = 0) ∧
      ∀ g b f, D.row S p g ((G g).tests.classOf ((twistedHeight (G g).α).compactCut b f)) =
        b (imageHeight L p g) * D.row S p g ((G g).tests.classOf f)) ∧
    (∀ g, SupportedOnCompact (Conjugators (rationalTwist M.α))
      (fun p : rationalPoints M.G => {p}) (fun p x => D.row S p g x)) ∧
    ∀ (φ : ∀ l g, (G g).tests.Test →ₗ[ℂ] (sourceChart (G l)).almost.Q),
      (∀ l g, ¬ l ≤ g → φ l g = 0) →
      (∀ l, S.Conjugation (φ l) H.δ H.q) →
      ∀ (p : rationalPoints M.G) (I : ∀ l, Module.Dual ℂ (sourceChart (G l)).almost.Q),
      (∀ g f, D.value p g f =
        ∑ l ∈ Finset.univ.filter (· ≤ g), I l (φ l g f)) →
      ∀ g x, D.row S p g x =
        ∑ l ∈ Finset.univ.filter (· ≤ g), I l (S.compactTheta (φ l) g x)

end Langlands.Stabilization.Local.Twisted
