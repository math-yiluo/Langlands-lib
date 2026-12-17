import Langlands.Endoscopy.Truncation.Equivariance
import Langlands.Endoscopy.Truncation.KernelFiniteness
import Langlands.Endoscopy.CentralPullback

/-! # Comparison of the first-variable truncated twisted kernel -/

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

/-- Geometric twisted sum with the multiplier on the first argument and
with the test changed by the same inverse automorphism as the argument. -/
def twistedColumn (b : A ≃ₜ* A) (ω : A →* Circle) (a : A) (f : A → ℂ) (y x : A) : ℂ :=
  (ω (b (x * a)) : ℂ) * TraceFormula.twistedKernel Γ b.symm (f ∘ b) (x * a) y

/-- First truncate in the first variable and only then take the diagonal. -/
def truncatedDiagonal (b : A ≃ₜ* A) (ω : A →* Circle) (a : A) (f : A → ℂ)
    (p : V T) (x : A) : ℂ := Λ₀ p (twistedColumn b ω a f x) x

/-- Pointwise comparison and the common scalar diagonal for later regularization. -/
def KernelComparison (b : A ≃ₜ* A) (w : V T ≃ₗ[ℝ] V T) : Prop :=
  ∀ (ω : A →* Circle) (χ : Z →* Circle), Continuous ω → Continuous χ →
    (∀ g ∈ Γ, ω g = 1) → (∀ J ⊆ simpleRelativeRoots i ν, TrivialOnRadical i ν ω J) →
    CarriesCharacter b ω χ χ →
    ((∀ z : Z, z.val ∈ Γ → χ z = 1) →
      ∃ d : Central.Datum Γ Z, d.θ = b.symm ∧ d.ω = ω ∧ d.χ = χ) ∧
    ∀ f : A → ℂ, KernelTest χ f →
      FiniteKernel (ContinuousMulEquiv.refl _) f ∧ FiniteKernel b.symm (f ∘ b) ∧
      ∀ (a : A) (p : V T),
        (∀ y : A, IsSection χ (Λ₀ p (twistedColumn b ω a f y)) ∧ ∀ x : A,
          let ψ := fun t => column f y (t * b a)
          ConvergesAt hG hi D hK hρ p (twistedColumn b ω a f y) x ∧
          ConvergesAt hG hi D hK hρ (w p) ψ (b x) ∧
          Λ₀ p (twistedColumn b ω a f y) x = (ω (b (x * a)) : ℂ) * Λ₀ (w p) ψ (b x) ∧
          (a ∈ K → ConvergesAt hG hi D hK hρ (w p) (column f y) (b (x * a)) ∧
            Λ₀ p (twistedColumn b ω a f y) x = weighted b.toMulEquiv ω a (Λ₀ (w p) (column f y)) x)) ∧
        ∃! k : Q → ℂ, ∀ x : A,
          k (Quotient.mk _ x) = truncatedDiagonal hG hi D hK hρ b ω a f p x ∧
          k (Quotient.mk _ x) = (ω (b (x * a)) : ℂ) *
            Λ₀ (w p) (fun t => column f x (t * b a)) (b x)

/-- Geometric compatibility suffices for comparison of the truncated kernels. -/
def KernelComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅))
      (e : G ≅ G) (σ : characterLattice T ≃ₗ[ℤ] characterLattice T) (w : V T ≃ₗ[ℝ] V T),
      Compatible hG hi D hK hρ e σ w → KernelComparison hG hi D hK hρ (adelicPointsIso F e) w

end Langlands.Endoscopy.Truncation
