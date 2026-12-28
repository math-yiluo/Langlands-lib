import Langlands.Stabilization.Local.TwistedSpectralMaps
import Langlands.Stabilization.Local.WeightedPadic.SpectrumComparison

/-! # All tempered presentations in the ordinary Levi maps -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted.OrbitalGerm (Dist)
open HarmonicAnalysis Spectral Weighted WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}

/-- A spectral model at each proper inclusion. Each model is indexed by
all tempered presentations of its lower group on small smooth spaces. -/
structure TemperedTower (H : PointLaws D S) where
  inc : ∀ l g, l < g → SourceLevi (G g) (G l)
  project : ∀ l g h, H.project l g = Weighted.leviHeight (inc l g h).L
  frame : ∀ l, SpectralFrame (G l)
  full : ∀ l, FullLattice (Weighted.heightLattice (frame l).n)
  admissible : ∀ l, AdmissibleCharacter (G l)
  J : ∀ l g, l < g → RationalFamily.{0} (G g) (G l) (Weighted.heightLattice (frame l).n)
  T : ∀ l g : N, l < g → Type
  V : ∀ l g : N, l < g → Type
  [add : ∀ l g h, AddCommGroup (V l g h)]
  [module : ∀ l g h, Module ℂ (V l g h)]
  P : ∀ l g h, TemperedModel.{0,0,0,0,0,_,0,0} (latticeOrbits (G l) (frame l).e)
    (rationalPoints (G g).G) (TemperedOmega.{0} (G l)) (T l g h) (V l g h)
  input : ∀ l g h, SpectralInput (frame l).e (J l g h) (P l g h)
  central : ∀ l g h, ∀ d : RealTorus (Weighted.heightLattice (frame g).n) →+
      RealTorus (Weighted.heightLattice (frame l).n), Continuous d →
      DualProjection (projectLinear (inc l g h) (frame l).e (frame g).e) d →
      ∀ τ, CentralEquivariant (basedAmbient (inc l g h) (frame g).e) d (J l g h τ)

attribute [instance] TemperedTower.add TemperedTower.module

/-- The trace and every upper weighted character use the same presentation. -/
def TemperedTower.Covers (B : TemperedTower H) (A : CharacterTower H) : Prop :=
  ∀ l, ∃ j : TemperedOmega.{0} (G l) → A.I l, Function.Surjective j ∧
    (∀ τ f, A.trace l (j τ) ((G l).tests.classOf f) = τ.trace f) ∧
    ∀ τ g h y f, A.coeff l g h (j τ) y f =
      rationalCoefficient (B.frame l).e (B.frame l).σ (B.J l g h) τ y f

def TwistedTemperedTowerStatement : Prop :=
  TemperedTraceStatement.{0,0} → SpectrumComparisonStatement.{0} → SpectralSupportLaws →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
    {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}
    (B : TemperedTower H),
    ∃ A : CharacterTower H, B.Covers A ∧
      (∀ l, Set.range (A.trace l) = {χ : Dist (G l).tests |
        ∃ τ : TemperedOmega.{0} (G l), ∀ f, χ ((G l).tests.classOf f) = τ.trace f}) ∧
      ∀ l g h, let U := B.inc l g h
        let e := (B.frame l).e
        let σ := (B.frame l).σ
        let J := B.J l g h
        (∃! Φ, IsRationalPhi U e σ J Φ) ∧
        ∀ hΦ : ∃! Φ, IsRationalPhi U e σ J Φ, ∀ f q,
          (∀ i y, A.slice l i y q = A.coeff l g h i y f) ↔ q = rationalPhiCompact U e σ J hΦ f

end Langlands.Stabilization.Local.Twisted
