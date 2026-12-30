import Langlands.Endoscopy.Cover.Levi.Reduction
import Langlands.Endoscopy.Cover.Levi.Unramified

/-! # The character comparing the canonical sections after norm inflation -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u v w

/-- Compare the canonical unramified splittings using the character identity
of Proposition 5.4.6(1). An asymmetric source index may lie over a symmetric one. -/
def UnramifiedTransportStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {I : Type v} {J : Type w} [Finite I] [Finite J]
    (D : CoverDatum F K S I) (E : CoverDatum F K T J)
    (π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet),
    D.IsDoubleCover → E.IsDoubleCover → D.CharacterFormulas → E.CharacterFormulas →
    (∀ a, D.Symmetric a → ∃ p, D.SharedUniformizer a p) →
    (∀ b, E.Symmetric b → ∃ p, E.SharedUniformizer b p) →
    ∀ (α χ : I → Kˣ → ℂˣ) (β : J → Kˣ → ℂˣ),
    D.IsUnramifiedChi α → E.IsUnramifiedChi β → D.IsChi χ → D.IsContinuous χ →
    ∀ (A : I → Finset (K ≃ₐ[F] K)),
    let N := fun a (x : Kˣ) => ∏ σ ∈ A a, Units.map (σ : K →* K) x
    (∀ a, ∀ x ∈ D.fieldUnits a, N a x ∈ E.fieldUnits (π a) ∧ χ a x = β (π a) (N a x)) →
    ∀ (b : Lie.AffinePoints S.toGrp F →ₜ* Lie.AffinePoints T.toGrp F)
      (g : D.DoubleCover →ₜ* E.DoubleCover),
    (∀ z, g (D.inl z) = E.inl z) → (∀ y, E.projection (g y) = b (D.projection y)) →
    ∀ (θ : GenuineCharacter D.inl) (φ : GenuineCharacter E.inl) (ψ : GenuineCharacter D.inl),
    D.HasChiCharacter α θ → E.HasChiCharacter β φ → D.HasChiCharacter χ ψ →
    (∀ y, ψ.val y = φ.val (g y)) →
    let ζ := χ / α
    D.IsZeta ζ ∧ D.IsContinuous ζ ∧
    (∀ a, ∀ x ∈ D.fieldUnits a,
      (D.Symmetric a ∨ ¬ E.Symmetric (π a) ∨ ‖(x : K)‖ = 1) → ζ a x = 1) ∧
    (∀ a, ¬ D.Symmetric a → E.Symmetric (π a) →
      ∀ p, E.SharedUniformizer (π a) p → ∀ x ∈ D.fieldUnits a,
      ∀ n : ℤ, ‖(N a x : K)‖ = ‖(p : K)‖ ^ n → ζ a x = (-1 : ℂˣ) ^ n) ∧
    ∃! ξ, D.HasZetaCharacter ζ ξ ∧
      (∀ x, ξ x ^ 2 = 1) ∧
      (∀ y, φ.val (g y) = θ.val y * ξ (D.projection y)) ∧
      ((∀ a, E.Symmetric (π a) → D.Symmetric a) → ξ = 1) ∧
      ∀ (s : Lie.AffinePoints S.toGrp F →ₜ* D.DoubleCover)
        (t : Lie.AffinePoints T.toGrp F →ₜ* E.DoubleCover),
        (∀ x, D.projection (s x) = x ∧ θ.val (s x) = 1) →
        (∀ x, E.projection (t x) = x ∧ φ.val (t x) = 1) →
        (∀ x, ∃! z : rootsOfUnity 2 ℂ, (z : ℂˣ) = ξ x ∧ g (s x) = E.inl z * t (b x)) ∧
        ((∀ x, g (s x) = t (b x)) ↔ ξ = 1)

end Langlands.Endoscopy.Cover
