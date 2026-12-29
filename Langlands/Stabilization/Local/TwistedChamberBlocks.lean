import Langlands.Stabilization.Local.TwistedTemperedTheta
import Langlands.Stabilization.Local.WeightedPadic.RationalWeightedCharacter

/-! # From fixed spaces in a rational chamber system to common trace blocks -/

noncomputable section
open scoped Topology
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open HarmonicAnalysis Spectral Weighted WeightedPadic Schwartz GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
  {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {e : HeightImage M.α ≃+ Λ} {κ : Type} {B : Type}
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B}

/-- There are full fixed-space blocks with the prescribed denominator
clearing property at arbitrarily small levels. Their regular sets may vary. -/
def CofinalBlocks (C : RationalChambers L e R a) (r : κ → V) : Prop :=
  ∀ τ : TemperedOmega.{0} M, ∀ U ∈ 𝓝 (1 : rationalPoints X.G),
    ∃ (N : OpenSubgroup (rationalPoints X.G)) (D : C.Block τ) (S : Set (RealTorus Λ)),
      (N : Set (rationalPoints X.G)) ⊆ U ∧ C.IsWeightBlock τ N D S ∧
      ClearsByCoroots r D.denominator

def TwistedChamberBlocksStatement : Prop :=
  TwistedInductionStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
    {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}
    (Y : TemperedTower H) (l : N) {κ : Type} (r : κ → Fin (Y.frame l).n → ℝ),
    (∀ g (h : l < g),
      ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℝ B)
        (_ : FiniteDimensional ℝ B) (R : Finset B) (a : Submodule ℝ B)
        (C : RationalChambers (Y.inc l g h) (Y.frame l).e R a),
        CofinalBlocks C r ∧ C.IsWeightedFamily (Y.J l g h)) →
    (∀ g (h : l < g) (τ : TemperedOmega.{0} (G l)),
      Y.J l g h τ ∈ blockCharacters (G g) (Weighted.heightLattice (Y.frame l).n) r) ∧
    Y.Blocks l (Y.frame l).e r

end Langlands.Stabilization.Local.Twisted
