import Langlands.Endoscopy.Tempered.CriticalCoordinatesStatement
import Langlands.Global.WeilLocalFactorsStatement
import Langlands.Automorphic.LocalDeterminantCharacter

/-! # Standard spherical coordinates on a linear Weil restriction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2500000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicWeilRestriction
open Langlands.Automorphic.DiscreteHeckeIsolation Langlands.Unramified
open Langlands.Stabilization.Spectral

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum

universe α β
attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType

/-- The actual matrix insertion for one finite place over the base. -/
def weilMatrixInclusion
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {W : GroupScheme (Spec (CommRingCat.of F))} (n : ℕ)
    (e : W ≅ AffineWeil.groupScheme F K
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)))
    (p : FinitePlace F) (w : FinitePlacesAbove K p) :
    FiniteLocalGL K n w.val →* PlaceGroupPoints F W (.inr p) :=
  (localInclusion F K e (.inr p) (.inr w.val)).comp
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
      (placeCompletion K (.inr w.val))).symm.toMonoidHom

/-- At good places, read the Satake scalar on each standard diagonal from the
characteristic polynomial on the corresponding Frobenius block. -/
def WeilSatake
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {r : ℕ} {X : HeckeStage F} (std : StandardCoordinates X K (r + 1))
    (e : X.G ≅ AffineWeil.groupScheme F K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))) : Prop :=
  ∀ᶠ p in cofinite, ∀ (hp : p ∉ X.U.bad) (w : FinitePlacesAbove K p)
    (x : FrobeniusLift (X.U.L p).toMatrixLGroup),
    let D := CompletionPadic.padicField w.val
    let j := std.index p hp w
    ∃ u : Eigenvalues (r + 1),
      Matrix.charpoly ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) =
        satakeProduct 1 u ∧
      ∀ i, X.U.eval p (Quotient.mk _ x) (weilMatrixInclusion (r + 1) e p w
        (standardDiagonal D r i)) = standardHeckeScalar D u i

/-- The adelic identification and determinant character reduce the standard
charts to the local Satake hypotheses of the Hecke stage. -/
def CriticalWeilStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {r : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} (H : HeckeLevi X A κ) (std : StandardCoordinates X K (r + 1))
    (χ : HeckeCharacter K)
    (e : X.G ≅ AffineWeil.groupScheme F K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))),
    (∃ L : AdelicLevels F X.G, L.L = X.U.K) →
    (∀ g, (H.B.ξ g : ℂ) = (χ.adelicDeterminant (r + 1)
      (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1) (ambientEquiv F K e g)) : ℂ)) →
    WeilSatake std e →
    StandardFactors H std χ.finiteUniformizerValue (ambientEquiv F K e).toMulEquiv ∧
      (X.U.SatakeSurjective → StandardCharts H std χ.finiteUniformizerValue)

end Langlands.Endoscopy.Tempered
