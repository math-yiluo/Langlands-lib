import Langlands.Stabilization.Local.TwistedGeometric
import Langlands.Stabilization.Local.TwistedProjected
import Langlands.Stabilization.Local.CentralAverage
import Langlands.Representation.Hecke.TestFunction

/-! # Compact weighted integrals on auxiliary character tests -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open HarmonicAnalysis StableSystem
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {N : Type} [PartialOrder N] [Fintype N]

/-- Compatible central extensions along the Levi inclusions. -/
structure CentralTower (Y : StableSpace F) (N : Type) where
  V : N → StableSpace F
  incl : ∀ g, TargetLevi (V g) Y
  U : UpperSource Y
  W : ∀ g, UpperSource (V g)
  measures : ∀ g, SourceRestriction (incl g).W.up (W g).D U.D
  Z : Type
  [comm : CommGroup Z]
  [top : TopologicalSpace Z]
  [group : IsTopologicalGroup Z]
  [sep : T2Space Z]
  [lc : LocallyCompactSpace Z]
  [ms : MeasurableSpace Z]
  [borel : BorelSpace Z]
  e : Z ≃ₜ* rationalPoints Y.E.C.toGrp
  dz : Measure Z
  [haar : dz.IsHaarMeasure]

attribute [instance] CentralTower.comm CentralTower.top CentralTower.group CentralTower.sep
  CentralTower.lc CentralTower.ms CentralTower.borel CentralTower.haar

namespace CentralTower
variable (B : CentralTower Y N)

def levi (g : N) : SourceLevi (B.W g).space B.U.space := ⟨(B.incl g).W.up, B.measures g⟩

def χ : B.Z →* ℂˣ := Y.S.χ.comp B.e.toMulEquiv.toMonoidHom

def center : B.Z →* rationalPoints Y.J :=
  Y.E.includeCenter.comp B.e.toMulEquiv.toMonoidHom

def embed (g : N) (z : B.Z) : rationalPoints (B.V g).J := (B.levi g).L.chart.i (B.center z)

def translate (g : N) (z : B.Z) : Module.End ℂ (B.W g).space.tests.Test :=
  (Hecke.TestFunction.leftTranslate (B.embed g z)).toLinearMap

abbrev TestsAt (g : N) := (B.V g).E.testSpace (B.V g).S.χ

variable {B} {D : PointFamily.{w} B.levi}
  {S : CompactSystem (fun g => (B.W g).space.tests)}

/-- The point and compact-map translation laws before subtraction.
The central projection has the character coinvariant kernel. -/
structure Laws (H : PointLaws D S) where
  kernel : ∀ g, IsCompact {z : B.Z | (twistedHeight (B.V g).φ).linear
    (Additive.ofMul (B.embed g z)) = 0}
  point : ∀ (p : rationalPoints Y.J) g z f, D.value p g (B.translate g z f) =
    D.value (B.center z⁻¹ * p) g f
  compact : ∀ l g, l < g → ∀ z f u, (B.W l).space.tests.classOf u = S.cφ l g f →
    S.cφ l g (B.translate g z f) = (B.W l).space.tests.classOf (B.translate l z u)
  proj : ∀ g, (B.W g).space.tests.Test →ₗ[ℂ] B.TestsAt g
  formula : ∀ g (f : SchwartzBruhat (rationalPoints (B.V g).J)) x,
    (proj g f).val x = ∫ z, f (B.embed g z * x) * (B.χ z : ℂ) ∂B.dz
  relations : ∀ g, CentralRelations B.χ (proj g) (B.translate g)

def value (D : PointFamily.{w} B.levi) (S : CompactSystem (fun g => (B.W g).space.tests))
    (g : N) (f : (B.W g).space.tests.Test) (p : rationalPoints Y.J) : ℂ :=
  D.row S p g ((B.W g).space.tests.classOf f)

end CentralTower

def TwistedCentralStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
    {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
    {H : PointLaws D S} (A : CentralTower.Laws H) (g : N),
    let T := CentralTower.value D S g
    (∀ f p, HasCompactSupport (fun z => T f (B.center z * p)) ∧
      Integrable (fun z => T f (B.center z * p) * (B.χ z : ℂ)) B.dz) ∧
    ∃! I : B.TestsAt g →ₗ[ℂ] (rationalPoints Y.J → ℂ),
      (∀ f p, I (A.proj g f) p = ∫ z, T f (B.center z * p) * (B.χ z : ℂ) ∂B.dz) ∧
      (∀ f z p, I f (B.center z * p) = (B.χ z : ℂ)⁻¹ * I f p) ∧
      ∀ f, ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
        ∀ p, Y.E.project p ∉ saturation (Conjugators (rationalTwist Y.θ)) Ω → I f p = 0

end Langlands.Stabilization.Local.Twisted
