import Langlands.Stabilization.Local.SpectralChange
import Langlands.Stabilization.Local.TwistedSpectralMaps
import Langlands.Stabilization.Local.HeightChange
import Langlands.Stabilization.Local.EpsilonSpectrum

/-! # Schwartz bounds and rationality of ordinary compact theta on a height lattice -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open HarmonicAnalysis Spectral Weighted WeightedPadic Schwartz EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}

/-- Smoothness and coroot rationality for the original weighted characters
in the chosen height coordinates. -/
def CharacterTower.Rational (A : CharacterTower H) (l : N)
    {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    (e : HeightImage (G l).α ≃+ Λ) {κ : Type z} (coroot : κ → V) : Prop :=
  ∀ g (h : l < g) (i : A.I l) (f : (G g).tests.Test),
    let B := A.model l g h
    ∀ d : RealTorus Λ →+ RealTorus (Weighted.heightLattice B.n),
      DualProjection (B.e.symm.trans e).toAddMonoidHom d →
      ∃ J : Torus Λ → ℂ, IsCorootRational coroot J ∧ TorusSmooth (imaginaryRestriction J) ∧
        ∀ t, imaginaryRestriction J t = B.P.spectrum.weighted (A.index l g h i) (d t) f

def TwistedThetaSpectrumStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
    {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}
    (A : CharacterTower H) (O : OrdinaryMaps H), A.Represents O →
    ∀ (l : N) {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V},
      FullLattice Λ → ∀ (e : HeightImage (G l).α ≃+ Λ) (T : HeightChange (chart (G l)) e)
        {κ : Type z} (coroot : κ → V), A.Rational l e coroot →
        let B := ((chart (G l)).reindex e).orb
        let π : Set (B.compact.Q →ₗ[ℂ] ℂ) := Set.range (A.trace l)
        (∀ g f, HasSpectrum B coroot (Submodule.span ℂ π) (T.classes (O.φ l g f))) ∧
        ∀ g x, HasSpectrum B coroot (Submodule.span ℂ π)
          (T.classes (S.compactTheta (O.φ l) g x))

end Langlands.Stabilization.Local.Twisted
