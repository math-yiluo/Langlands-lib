import Langlands.Endoscopy.Truncation.PairTransport
import Langlands.Global.AdelicRestrictionSplitCentreCanonical

/-! # Central characters and descent of truncated pullbacks -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces RationalPullback

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Γ" => rationalSubgroup F G
local notation "A" => AdelicGroupPoints F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "Q" => RestrictionSplitCentre.CanonicalQuotient F G
local notation "Λ₀" => truncation hG hi D hK hρ

/-- Sections on the split-centre quotient, written as equivariant functions. -/
def IsSection (χ : Z →* Circle) (f : A → ℂ) : Prop :=
  ∃ φ : Functions Γ, φ.val = f ∧ TransformsBy Γ Z χ φ

/-- Descent as an ordinary complex-valued function. -/
def Descends (f : A → ℂ) : Prop :=
  ∃! g : Q → ℂ, ∀ x : A, g (Quotient.mk _ x) = f x

/-- The central character after pulling back through `b` with multiplier `ω`. -/
def CarriesCharacter (b : A ≃ₜ* A) (ω : A →* Circle) (χ χ' : Z →* Circle) : Prop :=
  ∀ z z' : Z, b z.val = z'.val → χ' z = ω z'.val * χ z'

/-- Preservation of central equivariance by truncation and the weighted pullback. -/
def CentreAction (b : A ≃ₜ* A) : Prop :=
  (∀ z : A, b z ∈ Z ↔ z ∈ Z) ∧
  (∀ f : A → ℂ, IsSection 1 f ↔ Descends f) ∧
  (∀ (χ : Z →* Circle) (f : A → ℂ), IsSection χ f → ∀ p, IsSection χ (Λ₀ p f)) ∧
  ∀ (ω : A →* Circle), (∀ g ∈ Γ, ω g = 1) → Continuous ω →
    ∀ (χ : Z →* Circle), Continuous χ →
      (∃! χ' : Z →* Circle, Continuous χ' ∧ CarriesCharacter b ω χ χ') ∧
      ∀ (χ' : Z →* Circle), CarriesCharacter b ω χ χ' →
        ∀ (a : A) (f : A → ℂ), IsSection χ f → ∀ p,
          IsSection χ' (weighted b.toMulEquiv ω a f) ∧
          IsSection χ' (Λ₀ p (weighted b.toMulEquiv ω a f)) ∧
          IsSection χ' (weighted b.toMulEquiv ω a (Λ₀ p f))

/-- Split-centre descent for every scheme automorphism of a connected reductive group. -/
def SplitCentreStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (e : G ≅ G),
      CentreAction hG hi D hK hρ (adelicPointsIso F e)

end Langlands.Endoscopy.Truncation
