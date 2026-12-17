import Langlands.Endoscopy.Truncation.PairTransport

/-! # Equivariance of Arthur truncation under a change of argument -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces RationalPullback

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Δ" => simpleRelativeRoots i ν
local notation "X" => characterLattice T
local notation "Γ" => rationalSubgroup F G
local notation "A" => AdelicGroupPoints F G
local notation "H₀" => height hi hK hρ
local notation "τ̂" => ArthurRelative.tauHat hG hi ν D
local notation "Λ₀" => truncation hG hi D hK hρ

/-- Finiteness and integrability for the actual expansion at a point. -/
def ConvergesAt (p : V T) (φ : A → ℂ) (x : A) : Prop :=
  ∀ S ∈ (simpleFinset ν hG hi).powerset,
    (∀ y, HasConstantTerm F i ν (S : Set X) φ y) ∧
    {c : ParabolicRationalCosets F (Standard.parabolicHom i ν (S : Set X)) |
      τ̂ (S : Set X) Δ (H₀ (((Quotient.out c : Γ) : A) * x) - p) ≠ 0}.Finite

/-- Geometric conditions on the inverse twist, its character map and its parameter map. -/
structure Compatible (e : G ≅ G) (σ : X ≃ₗ[ℤ] X) (w : V T ≃ₗ[ℝ] V T) : Prop where
  simple : σ '' Δ = Δ
  pairs : ∀ J ⊆ Δ, MatchesPair i ν e J (σ '' J)
  height_map : ∀ x, H₀ (adelicPointsIso F e x) = w (H₀ x)
  cone : ∀ J ⊆ Δ, ∀ v, τ̂ (σ '' J) Δ (w v) = τ̂ J Δ v

/-- The arbitrary translate and compact translate formulas, including commutation at
fixed parameters. `b` acts on arguments, so the chart automorphism is its inverse. -/
def Equivariant (b : A ≃ₜ* A) (w : V T ≃ₗ[ℝ] V T) : Prop :=
  ∃ hb : ∀ x, b.symm x ∈ Γ ↔ x ∈ Γ,
    ∀ (ω : A →* Circle) (hω : ∀ g ∈ Γ, ω g = 1), Continuous ω →
      (∀ J ⊆ Δ, TrivialOnRadical i ν ω J) →
      ∀ (d : Γ) (a : A) (φ : Functions Γ), IsLocallyBoundedInvariant Γ φ.val →
        ∀ (p : V T) (x : A),
        let U := (action Γ b.toMulEquiv.symm hb ω hω d a φ).val
        let ψ := fun y => φ.val (y * b a)
        ConvergesAt hG hi D hK hρ p U x ∧
        ConvergesAt hG hi D hK hρ (w p) ψ (b x) ∧
        Λ₀ p U x = (ω (b (x * a)) : ℂ) * Λ₀ (w p) ψ (b x) ∧
        (a ∈ K → ConvergesAt hG hi D hK hρ (w p) φ.val (b (x * a)) ∧
          Λ₀ p U x = weighted b.toMulEquiv ω a (Λ₀ (w p) φ.val) x ∧
          (w p = p → Λ₀ p U x = weighted b.toMulEquiv ω a (Λ₀ p φ.val) x))

/-- Equivariance for compatible automorphisms, and the identity specialization. -/
def EquivarianceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
      (hρ : Function.Bijective (restrictToTorus F i ν ∅)),
      (∀ (e : G ≅ G) (σ : characterLattice T ≃ₗ[ℤ] characterLattice T) (w : V T ≃ₗ[ℝ] V T),
        Compatible hG hi D hK hρ e σ w → Equivariant hG hi D hK hρ (adelicPointsIso F e) w) ∧
      Equivariant hG hi D hK hρ (ContinuousMulEquiv.refl _) (LinearEquiv.refl ℝ _)

end Langlands.Endoscopy.Truncation
