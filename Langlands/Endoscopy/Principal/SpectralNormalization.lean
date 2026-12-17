import Langlands.Endoscopy.Principal.SpectralCharacter
import Langlands.Endoscopy.WhittakerTwist
import Langlands.Representation.Whittaker.Twist
import Langlands.Representation.RealReductive.Representation

/-! # Comparison of the normalized operators on the generating component -/

open SemidirectProduct Langlands.RealReductive Langlands.Whittaker

noncomputable section
namespace Langlands.Endoscopy.Principal

universe u a d r

section Generic
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {N : Subgroup G} {ψ : N →* ℂˣ} {ρ : Representation ℂ G V} {θ : MulAut G}
  {ℓ : functionals N ψ ρ}

/-- On the module carrying the Whittaker functional the same operator works. -/
def twistWhittaker (χ : G →* ℂˣ) (hN : ∀ n : N, χ n.val = 1)
    (hθ : ∀ g, χ (θ g) = χ g) (T : WhittakerTwist θ ρ ℓ) :
    WhittakerTwist θ (Langlands.twist χ ρ) (twistFunctional N ψ χ hN ρ ℓ) where
  op := T.op
  nonzero := (map_ne_zero_iff (twistFunctionalEquiv N ψ χ hN ρ)
    (twistFunctionalEquiv N ψ χ hN ρ).injective).mpr T.nonzero
  intertwine g x := by
    change T.op ((χ g : ℂ) • ρ g x) = (χ (θ g) : ℂ) • ρ (θ g) (T.op x)
    rw [map_smul, T.intertwine, hθ]
  normalized := T.normalized

open Langlands.GeneralLinear Langlands.HarmonicAnalysis in
/-- The generic GL coefficient with the signed conjugate inverse transpose,
standard Whittaker character and inflation by the determinant. -/
theorem glWhittakerCoset {F E : Type*} [Field F] [Field E] [Algebra F E]
    [TopologicalSpace E] (σ : E ≃ₐ[F] E) (n : ℕ) (hσ : σ * σ = 1)
    (ω : UnitaryAdditiveCharacter E) (χD : Eˣ →* ℂˣ)
    (hθ : ∀ g, χD (determinant (glTwist σ (n + 1) hσ g)) = χD (determinant g))
    (π : Representation ℂ (GeneralLinear (n + 1) E) V)
    (Ω : functionals (upperUnipotent (n + 1) E) (standardCharacter ω n) π)
    (T : WhittakerTwist (glTwist σ (n + 1) hσ) π Ω)
    (δ : GeneralLinear (n + 1) E) (x : V) :
    let χ := χD.comp determinant
    let hN := determinantCharacter_unipotent (n := n) χD
    let Ω' := twistFunctional _ _ χ hN π Ω
    let T' := twistWhittaker χ hN hθ T
    (coefficientMap (Langlands.twist χ π) Ω' (T'.op x)).val δ =
      (χD (determinant δ) : ℂ) * (coefficientMap π Ω (T.op x)).val δ := by
  exact (congrFun (twistFunction_coefficient _ _ (χD.comp determinant)
    (determinantCharacter_unipotent χD) π Ω (T.op x)) δ).symm
end Generic

section Normalization
variable {G : Type u} [Group G] [TopologicalSpace G] {θ : MulAut G}
  {π σ : HilbertRepresentation.{u,r} G}

/-- A common dense realization, allowing descent from a generic standard module.
The operators are normalized separately before and after twisting. -/
def WhittakerDescent (θ : MulAut G) (N : Subgroup G) (ψ : N →* ℂˣ)
    (χ : G →* ℂˣ) (hN : ∀ n : N, χ n.val = 1)
    (π σ : HilbertRepresentation.{u,r} G) (e : π.Space ≃L[ℂ] σ.Space)
    (B : π.Space →L[ℂ] π.Space) (C : σ.Space →L[ℂ] σ.Space) : Prop :=
  ∃ (V : Type r) (_ : AddCommGroup V) (_ : Module ℂ V)
    (ρ : Representation ℂ G V) (ℓ : functionals N ψ ρ)
    (T : WhittakerTwist θ ρ ℓ)
    (U : WhittakerTwist θ (Langlands.twist χ ρ) (twistFunctional N ψ χ hN ρ ℓ))
    (j : V →ₗ[ℂ] π.Space), DenseRange j ∧
    (Function.Injective (coefficientMap ρ ℓ) ∨
      ∀ S : V ≃ₗ[ℂ] V, (∀ g x, S (ρ g x) = ρ g (S x)) → ∃ c : ℂ, ∀ x, S x = c • x) ∧
    (∀ g x, j (ρ g x) = π.action g (j x)) ∧
    (∀ g x, e (j (Langlands.twist χ ρ g x)) = σ.action g (e (j x))) ∧
    (∀ x, B (j x) = j (T.op x)) ∧ (∀ x, C (e (j x)) = e (j (U.op x)))

/-- A choice of scalar coordinate on the line of bounded theta-intertwiners.
Only its restriction to that line matters. -/
def ScalesIntertwiners (θ : MulAut G) (π : HilbertRepresentation.{u,r} G)
    (B : π.Space →L[ℂ] π.Space) (l : (π.Space →L[ℂ] π.Space) →ₗ[ℂ] ℂ) : Prop :=
  l B = 1 ∧ ∀ X : π.Space →L[ℂ] π.Space,
    (∀ g x, X (π.action g x) = π.action (θ g) (X x)) → ∃ c : ℂ, X = c • B

/-- Extra compatibility for a packet normalization given by scalar coordinates,
including members with no Whittaker model. -/
def CompatibleScales (θ : MulAut G) (π σ : HilbertRepresentation.{u,r} G)
    (e : π.Space ≃L[ℂ] σ.Space) (B : π.Space →L[ℂ] π.Space)
    (C : σ.Space →L[ℂ] σ.Space) : Prop :=
  ∃ (l : (π.Space →L[ℂ] π.Space) →ₗ[ℂ] ℂ) (m : (σ.Space →L[ℂ] σ.Space) →ₗ[ℂ] ℂ),
    ScalesIntertwiners θ π B l ∧ ScalesIntertwiners θ σ C m ∧
    ∀ (X : π.Space →L[ℂ] π.Space) (Y : σ.Space →L[ℂ] σ.Space),
      (∀ g x, X (π.action g x) = π.action (θ g) (X x)) →
      (∀ x, Y (e x) = e (X x)) → m Y = l X
end Normalization

/-- Recognition of the new extension from its normalization on the generator.
The second alternative is a separate packet normalization input. -/
def SpectralNormalizationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] (θ : MulAut G)
    {A : Type a} [Group A] (φ : A →* MulAut G) (a : A), GeneratesTwist φ a θ →
    ∀ {D : Type d} [CommGroup D] [TopologicalSpace D] (q : G →* D) (χD : D →* ℂˣ),
      Continuous q → Continuous χD →
    ∀ (h : ∀ b g, χD (q (φ b g)) = χD (q g)) (N : Subgroup G) (ψ : N →* ℂˣ),
      (∀ n : N, ∃ m : N, θ n = m.val ∧ ψ n = ψ m) →
    ∀ (hN : ∀ n : N, (χD.comp q) n.val = 1) (π σ : HilbertRepresentation.{u,r} G)
      (e : π.Space ≃L[ℂ] σ.Space), (∀ g x, σ.action g (e x) = (χD (q g) : ℂ) • e (π.action g x)) →
    ∀ (P : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space)) (Q : (G ⋊[φ] A) →* (σ.Space →L[ℂ] σ.Space)),
      P.comp inl = π.action → Q.comp inl = σ.action →
      (WhittakerDescent θ N ψ (χD.comp q) hN π σ e (P (inr a)) (Q (inr a)) ∨
        CompatibleScales θ π σ e (P (inr a)) (Q (inr a))) →
      (∀ x, Q (inr a) (e x) = e (P (inr a) x)) ∧
      ∀ p x, Q p (e x) = (cosetCharacter (φ := φ) q χD h p : ℂ) • e (P p x)

end Langlands.Endoscopy.Principal
