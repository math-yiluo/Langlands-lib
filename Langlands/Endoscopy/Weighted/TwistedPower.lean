import Langlands.Endoscopy.Weighted.TwistedJordan
import Langlands.GroupScheme.GaloisPointRational
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Center

/-! # Rational powers in the semidirect product over a splitting extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry SemidirectProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison

universe u v w

section Chart

variable {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]
  (G : GroupScheme (Spec (CommRingCat.of F))) {C : Type w} [Group C]
  (φ : C →* MulAut (rationalPoints (baseChanged F E G)))

/-- Ordinary rational points in the semidirect product over `E`. -/
def chartInclusion : rationalPoints G →* rationalPoints (baseChanged F E G) ⋊[φ] C :=
  inl.comp (rationalExtend F E G)

variable {X : Type v} (B : TwistedSpace (rationalPoints G) X) (o : X)
  (t : rationalPoints (baseChanged F E G)) (θ : C)

/-- The chart based at `t o` over `E`, written using the rational origin `o`. -/
def twistedChart (δ : X) : rationalPoints (baseChanged F E G) ⋊[φ] C :=
  ⟨rationalExtend F E G ((B.chart o).symm δ) * t⁻¹, θ⟩

/-- Algebraic conditions on the pinned automorphism and the change of origin.
The two exponents are bounds on the component order and on the central cocycle. -/
structure IsPinnedChart (p a b : ℕ) : Prop where
  component : 0 < a ∧ p.Coprime a ∧ θ ^ a = 1
  exponent : 0 < b ∧ p.Coprime b
  action : ∀ g, φ θ (rationalExtend F E G g) = t * rationalExtend F E G (B.ad o g) * t⁻¹
  equivariant : ∀ (σ : E ≃ₐ[F] E) y,
    rationalConjugate F E G σ (φ θ y) = φ θ (rationalConjugate F E G σ y)
  cocycle : ∀ σ : E ≃ₐ[F] E, let z := rationalConjugate F E G σ t * t⁻¹
                            z ∈ Subgroup.center _ ∧ z ^ b = 1

end Chart

/-- Both translations are represented by multiplication. One prime-to-`p` power
lands in the rational group, and simultaneously in the pullback of each stable
subgroup containing the correction and the original coordinate. -/
def TwistedPowerStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    {C : Type w} [Group C] (φ : C →* MulAut (rationalPoints (baseChanged F E G)))
    {X : Type v} (B : TwistedSpace (rationalPoints G) X) (o : X)
    (t : rationalPoints (baseChanged F E G)) (θ : C) (p a b : ℕ),
    IsPinnedChart E G φ B o t θ p a b →
    let i := chartInclusion E G φ
    let j := twistedChart E G φ B o t θ
    let e := rationalExtend F E G
    (∀ g δ, j (B.left g δ) = i g * j δ) ∧
    (∀ δ g, j (B.right δ g) = j δ * i g) ∧
    (∀ δ, HasPrimeToPowerIn p (j δ) i.range) ∧
    ∀ δ (J : Subgroup (rationalPoints (baseChanged F E G))),
      t ∈ J → (∀ y ∈ J, φ θ y ∈ J) → e ((B.chart o).symm δ) ∈ J →
      j δ ^ (a * b) ∈ (J.comap e).map i

end Langlands.Endoscopy.Weighted
