import Langlands.Stabilization.Local.TwistedTemperedTheta
import Langlands.Stabilization.Local.TwistedTemperedTowerProof
import Langlands.Stabilization.Local.TwistedSpectralMapsProof
import Langlands.Stabilization.Local.TwistedBlockSpectrumProof
import Langlands.Stabilization.Local.TwistedThetaSpectrumProof

/-! # Ordinary compact theta for the simultaneous tempered tower -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open HarmonicAnalysis Spectral Weighted WeightedPadic Schwartz EndoscopicSpectrum GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}

private theorem conjugates_of_covers {B : TemperedTower H} {A : CharacterTower H}
    (hc : B.Covers A) (hb : B.Conjugates) : A.Conjugates := by
  refine ⟨hb.1, ?_⟩
  intro l g h a f i y
  obtain ⟨j, onto, tr, coeff⟩ := hc l
  obtain ⟨τ, rfl⟩ := onto i
  rw [coeff, hb.2]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (tr τ ((twistedHeight (G l).α).compactCut (HeightChart.point y) (H.q g a l f))).symm
  · apply Finset.sum_congr rfl
    intro k _
    split
    · exact (coeff τ k _ y _).symm
    rfl

theorem TemperedTower.Blocks.rational [CharZero F] {B : TemperedTower H} {l : N}
    {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {e : HeightImage (G l).α ≃+ Λ} {κ : Type z} {r : κ → V} (blocks : B.Blocks l e r)
    (laws : TemperedTraceStatement.{0,0}) (poly : IntegratedPolynomialStatement.{0,z,0,0,0,0})
    (wt : WeightedCharacterStatement.{0,z,0,0,0,0,0}) (full : FullLattice Λ) :
    (B.tower laws).Rational l e r := by
  apply twistedBlockSpectrum poly wt (B.tower laws) l full e r
  intro g h i Q d hd
  obtain ⟨τ, he⟩ := B.weight laws l g h i
  exact (congrArg (fun j => (fun s => j (d s)) ∈
    Submodule.span ℂ (blockCharacters (G g) Λ r)) he).mpr (blocks g h τ d hd)

theorem twistedTemperedTheta : TwistedTemperedThetaStatement.{w,z} := by
  intro laws cmp support phi hs pw wc co poly wt F _ _ _ _ _ M N _ _ G L D S H B hb
  let A := B.tower laws
  obtain ⟨range, comp⟩ := B.realization laws cmp support
  obtain ⟨O, rep, _⟩ := twistedSpectralMaps support phi hs pw wc co A
    (conjugates_of_covers (B.covers laws) hb)
  refine ⟨A, O, B.covers laws, rep, range, ?_, ?_⟩
  · intro l g h
    obtain ⟨hΦ, eq⟩ := comp l g h
    exact ⟨hΦ, LinearMap.ext fun f => (eq hΦ f _).mp (rep l g h f)⟩
  intro l V _ _ Λ full e T κ r blocks
  have rat : A.Rational l e r := blocks.rational laws poly wt full
  refine ⟨rat, ?_⟩
  have out := twistedThetaSpectrum A O rep l full e T r rat
  let W := ((chart (G l)).reindex e).orb
  let P (π : Set (W.compact.Q →ₗ[ℂ] ℂ)) :=
    (∀ g f, HasSpectrum W r (Submodule.span ℂ π) (T.classes (O.φ l g f))) ∧
    ∀ g x, HasSpectrum W r (Submodule.span ℂ π)
      (T.classes (S.compactTheta (O.φ l) g x))
  exact (congrArg P (range l)).mp out

end Langlands.Stabilization.Local.Twisted
