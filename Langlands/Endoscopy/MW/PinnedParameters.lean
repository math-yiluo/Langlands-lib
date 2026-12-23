import Langlands.Endoscopy.MW.CharacterExtension
import Langlands.Endoscopy.MW.Triplet
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotient

/-! # Pinned representatives of central Weil parameters -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open AlgebraicFundamentalGroup Cover LocalDuality Multiplicative

attribute [local instance] geometricAffine

variable {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) (d : GaloisPinningData F (AlgebraicClosure F) G)
  {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

/-- The cocharacter projection for the torus in the pinning. -/
def pinnedProjection : (pinningDatum d).Y →ₗ[ℤ] fundamentalGroup F G (AlgebraicClosure F) hG :=
  (torusFundamentalMap F (AlgebraicClosure F) d.torus
    ⟨AlgebraicClosure F, inferInstance, inferInstance, d.isSplitTorus⟩ G hG d.inclusion).toLinearMap

/-- On every cocharacter, the pinned cocycle evaluates the central parameter
at its class in the algebraic fundamental group. -/
def InPinnedCoordinates (a : CentralParameters ρ hG) (b : WeilCocycles d ρ) : Prop :=
  ∀ w y, (b.val w).val (ofAdd y) = AnalyticDual.character _ (a.val w)
    (ofAdd (pinnedProjection hG d y))

/-- A homomorphism on pinned classes realizes a family of characters if it
has the prescribed value on every representative in fundamental group coordinates. -/
def RealizesCharacters (R : CharacterFamily ρ)
    (ω : WeilClass d ρ →* (rationalPoints G →* ℂˣ)) : Prop :=
  ∀ a b, InPinnedCoordinates hG d ρ a b → ω (centralClass _ _ b) = R G hG a

/-- The pinned and fundamental group coordinates agree on cocycles and classes.
A natural extension of a torus law determines a continuous character for every class. -/
def PinnedParametersStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)),
    (∃! e : CentralParameters ρ hG ≃* WeilCocycles d ρ,
      ∀ a, InPinnedCoordinates hG d ρ a (e a)) ∧
    (∀ a b a' b', InPinnedCoordinates hG d ρ a b → InPinnedCoordinates hG d ρ a' b' →
      (SameParameter ρ a a' ↔ centralClass _ _ b = centralClass _ _ b')) ∧
    ∀ [TopologicalSpace F] (L : TorusLaw ρ) (R : CharacterFamily ρ), ExtendsLaw ρ L R →
      (∃! ω, RealizesCharacters hG d ρ R ω) ∧
      ∀ ω, RealizesCharacters hG d ρ R ω → ∀ c, PointContinuous hG (ω c)

end Langlands.Endoscopy.MW
