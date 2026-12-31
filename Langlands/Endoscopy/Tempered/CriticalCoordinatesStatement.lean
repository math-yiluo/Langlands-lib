import Langlands.Endoscopy.Tempered.CriticalSatakeStatement
import Langlands.Stabilization.Spectral.AdelicSpectralLabel

/-! # Standard coordinates from local factors of the adelic group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme Langlands.Analysis
open Langlands.Unramified Langlands.Stabilization.Spectral

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum

universe α β

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear K (Fin n))
  inferInstance

/-- The linear local factor at each place above a good base place, the
compact subgroup there and the normalization on the standard diagonals. -/
def StandardFactors
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {r : ℕ} {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} (H : HeckeLevi X A κ) (std : StandardCoordinates X K (r + 1))
    (τ : FinitePlace K → ℂˣ)
    (e : AdelicGroupPoints F X.G ≃* AdelicGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))) : Prop :=
  let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
  ∀ᶠ p in cofinite, ∀ (hp : p ∉ X.U.bad) (w : FinitePlacesAbove K p),
    let D := CompletionPadic.padicField w.val
    let S := Correspondence.sphericalSubgroup D r
    ∃ inc : FiniteLocalGL K (r + 1) w.val →* PlaceGroupPoints F X.G (.inr p),
      (∀ g, e (ofPlace F X.G (.inr p) (inc g)) = ofPlace K G (.inr w.val)
        ((GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of K)
          (placeCompletion K (.inr w.val))).symm g)) ∧
      (∀ g, inc g ∈ X.U.K p ↔ g ∈ S) ∧
      (∀ k ∈ X.U.K p, ∃ b ∈ S, ∀ g, Commute ((inc b)⁻¹ * k) (inc g)) ∧
      (∀ i, (H.B.ξ (ofPlace F X.G (.inr p) (inc (standardDiagonal D r i))) : ℂ) =
        (τ w.val : ℂ) ^ i.val) ∧
      ∀ x : FrobeniusLift (X.U.L p).toMatrixLGroup,
        let j := std.index p hp w
        ∃ u : Eigenvalues (r + 1),
          Matrix.charpoly ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) =
            satakeProduct 1 u ∧
          ∀ i, X.U.eval p (Quotient.mk _ x) (inc (standardDiagonal D r i)) =
            standardHeckeScalar D u i

/-- The same local factors and the same canonical isometry suffice
simultaneously for all irreducible subrepresentations of the main action. -/
def CriticalCoordinatesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {r : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} (H : HeckeLevi X A κ) (std : StandardCoordinates X K (r + 1))
    (τ : FinitePlace K → ℂˣ),
    let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
    let hG := isConnectedReductive_generalLinear K (Fin (r + 1))
    (∃ L : AdelicLevels F X.G, L.L = X.U.K) → X.U.SatakeSurjective →
    ∀ (e : AdelicGroupPoints F X.G ≃* AdelicGroupPoints K G)
      (T : Lp ℂ 2 (canonicalMeasure F X.G) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure K G)),
      (∀ g y, T (canonicalL2RightAction F X.G centralSplitTorusCharacter H.inductionData.hG g y) =
        canonicalL2RightAction K G centralSplitTorusCharacter hG (e g) (T y)) →
      StandardFactors H std τ e → StandardCharts H std τ

end Langlands.Endoscopy.Tempered
