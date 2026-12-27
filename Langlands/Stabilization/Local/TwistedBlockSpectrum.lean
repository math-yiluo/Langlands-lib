import Langlands.Stabilization.Local.TwistedThetaSpectrum
import Langlands.Stabilization.Local.WeightedPadic.IntegratedPolynomial

/-! # Coroot denominators for finite blocks of weighted characters -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open HarmonicAnalysis Spectral Weighted WeightedPadic Schwartz GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type z} [AddCommGroup V] [Module ℝ V]
  {Λ : AddSubgroup V} {κ : Type z}

/-- Complexification of a finite phase polynomial. -/
def laurent (c : Λ →₀ ℂ) (t : Torus Λ) : ℂ :=
  c.sum fun x a => monomial x t * a

/-- After multiplication by a Laurent polynomial the block denominator
is a product of factors on the prescribed coroot rays. -/
def ClearsByCoroots (r : κ → V) (c : Λ →₀ ℂ) : Prop :=
  ∃ L : List (↥Λ × ℂ), OnCorootRays r L ∧
    ∃ q ∈ regular Λ, denominator L = laurent c * q

/-- Induced action and its chamber weights in common height coordinates. -/
structure TraceBlocks (X : SourceSpace F) (Λ : AddSubgroup V) (r : κ → V) where
  E : Type
  [group : AddCommGroup E]
  [moduleE : Module ℂ E]
  action : InducedAction Λ (rationalPoints X.G) E
  polynomial : action.CompactPolynomial
  B : Type
  [norm : NormedAddCommGroup B]
  [inner : InnerProductSpace ℝ B]
  [dim : FiniteDimensional ℝ B]
  Φ : Finset B
  a : Submodule ℝ B
  roots : IsRootSet Φ
  levi : IsLeviSpace Φ a
  I : Type
  block : I → WeightBlock.{z,0,0,0} Λ E a
  covers : CoversFinite block
  locus : Set (RealTorus Λ)
  dense : Dense locus
  good : ∀ i, (block i).Regular Φ locus
  compatible : CompatibleBlocks block locus
  poles : ∀ i, ClearsByCoroots r (block i).denominator

attribute [instance] TraceBlocks.group TraceBlocks.moduleE TraceBlocks.norm
  TraceBlocks.inner TraceBlocks.dim

def blockCharacters (X : SourceSpace F) (Λ : AddSubgroup V) (r : κ → V) :
    Set (RealTorus Λ → Distribution (rationalPoints X.G)) :=
  {J | ∃ T : TraceBlocks X Λ r, ∀ W, HasBlockWeights T.block W →
    J = T.action.weightedCharacter X.D.dg W}

def TwistedBlockSpectrumStatement : Prop :=
  IntegratedPolynomialStatement.{0,z,0,0,0,0} → WeightedCharacterStatement.{0,z,0,0,0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
    {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}
    (A : CharacterTower H) (l : N) {V : Type z} [AddCommGroup V] [Module ℝ V]
    {Λ : AddSubgroup V}, FullLattice Λ → ∀ (e : HeightImage (G l).α ≃+ Λ)
    {κ : Type z} (r : κ → V),
    (∀ g (h : l < g) (i : A.I l),
      let B := A.model l g h
      ∀ d : RealTorus Λ →+ RealTorus (heightLattice B.n),
        DualProjection (B.e.symm.trans e).toAddMonoidHom d →
        (fun t => B.P.spectrum.weighted (A.index l g h i) (d t)) ∈
          Submodule.span ℂ (blockCharacters (G g) Λ r)) →
    A.Rational l e r

end Langlands.Stabilization.Local.Twisted
