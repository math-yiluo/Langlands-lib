import Langlands.Stabilization.Local.TwistedInvariant
import Langlands.Stabilization.Local.Weighted.SpectralPhiStatement
import Langlands.Stabilization.Local.Weighted.SpectralSupportStatement

/-! # Ordinary maps in the compact recursion from weighted character coefficients -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open HarmonicAnalysis Spectral Weighted WeightedPadic Weighted.LeviSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X Y M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}

/-- Inputs before deriving the two support properties of the spectral model. -/
def CharacterInputs {U : SourceLevi X Y} (A : LeviSpectrum U) (B : SpectralFrame X) : Prop :=
  A.P.Regular ∧ A.P.FiniteAtLevel ∧ A.P.PaleyWiener ∧
  (∀ (j : A.T) (f : X.tests.Test),
    Nonempty ((A.P.orbit j).DescentSeries (fun x => A.P.J x f))) ∧
  ∀ d : RealTorus (heightLattice B.n) →+ RealTorus (heightLattice A.n),
    Continuous d → DualProjection (A.relativeProjection B) d →
    ∀ i, CentralEquivariant (relativeChart U B) d (A.P.spectrum.weighted i)

/-- Common trace labels allow the same Levi representation to occur in
several weighted character models with different lattice coordinates. -/
structure CharacterTower (H : PointLaws D S) where
  inc : ∀ l g, l < g → SourceLevi (G g) (G l)
  project : ∀ l g h, H.project l g = leviHeight (inc l g h).L
  frame : ∀ g, SpectralFrame (G g)
  model : ∀ l g h, LeviSpectrum (inc l g h)
  inputs : ∀ l g h, CharacterInputs (model l g h) (frame g)
  π : ∀ l g h, (model l g h).I → PadicTraceBound.Unitary.{0} (G l)
  traces : ∀ l g h, (model l g h).RealizesTraces (π l g h)
  I : N → Type
  index : ∀ l g h, I l → (model l g h).I
  onto : ∀ l g h, Function.Surjective (index l g h)
  trace : ∀ l, I l → (G l).tests.Q →ₗ[ℂ] ℂ
  agree : ∀ l g h i, (π l g h (index l g h i)).trace = trace l i

namespace CharacterTower
variable (A : CharacterTower H)

def coeff (l g : N) (h : l < g) (i : A.I l) (y : HeightImage (G l).α)
    (f : (G g).tests.Test) : ℂ :=
  let T := A.model l g h
  T.P.spectrum.weightedCoefficient T.σ (A.index l g h i) (T.e y) f

def slice (l : N) (i : A.I l) (y : HeightImage (G l).α)
    (q : (sourceChart (G l)).almost.Q) : ℂ :=
  Schwartz.classCoefficient (sourceChart (G l)) (A.trace l i) q y

/-- Conjugation at the level of weighted characters, with the diagonal
trace separated from the strictly intermediate weighted terms. -/
def Conjugates : Prop :=
  (∀ g a f, (G g).tests.classOf (H.δ g a f) = 0) ∧
  ∀ l g (h : l < g) a f i y,
    A.coeff l g h i y (H.δ g a f) =
      A.slice l i y ((sourceChart (G l)).ofCompact ((G l).tests.classOf (H.q g a l f))) +
        ∑ k ∈ Finset.univ.filter (· < g),
          if hk : l < k then A.coeff l k hk i y (H.q g a k f) else 0

def Represents (O : OrdinaryMaps H) : Prop :=
  ∀ l g (h : l < g) f i y, A.slice l i y (O.φ l g f) = A.coeff l g h i y f

end CharacterTower

def TwistedSpectralMapsStatement : Prop :=
  SpectralSupportLaws → SpectralPhiLaws →
  HeightSupportStatement.{0,0,0,0,0,0} → PaleyWienerRealizationStatement.{0,0,0,0,0,0,0,0} →
  WeightedCharacterPhiStatement.{0,0,0,0,0,0} → HeightCoordinatesStatement.{0,0,0,0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
    {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}
    (A : CharacterTower H), A.Conjugates →
    ∃ O : OrdinaryMaps H, A.Represents O ∧ (∀ O', A.Represents O' → O'.φ = O.φ) ∧
      (∀ l g, l < g → (chart (G l)).UniformAlmostLevel (chart (G g)) (O.φ l g)) ∧
      ∀ P : PointMeasures D, P.Presentation →
        ∃ I, O.IsInvariant P I ∧ (∀ I', O.IsInvariant P I' → I' = I) ∧
          ∀ d g x, P.compact S g d x =
            ∑ l ∈ Finset.univ.filter (· ≤ g), I l d (S.compactTheta (O.φ l) g x)

end Langlands.Stabilization.Local.Twisted
