import Langlands.Endoscopy.Cover.DoubleCover

/-! # Signs on fibres of the root cover -/

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v

/-- The signed product formula and genuineness, without topology on the splitting field. -/
def CoverDatum.HasAlgebraicChiCharacter {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
    (D : CoverDatum F K T R) (χ : R → Kˣ → ℂˣ) (θ : D.DoubleCover →* ℂˣ) : Prop :=
  (∀ p : D.SignedLift, θ (D.toCover p) = (p.1 : ℂˣ) * D.orbitProduct χ p.2) ∧
  ∀ z, θ (D.inl z) = (z : ℂˣ)

/-- In the presence of χ-data the algebraic quotient has the prescribed kernel.
Each nonempty fibre is a sign torsor, also over an infinite splitting field. -/
def VerticalCharacterStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (R : Type v) [Finite R]
    (D : CoverDatum F K T R) (χ : R → Kˣ → ℂˣ), D.IsChi χ →
      (∃! θ, D.HasAlgebraicChiCharacter χ θ) ∧ Function.Injective D.inl ∧
      (∀ p, D.toCover p = 1 ↔ D.TrivialLift p) ∧
      ∀ x y : D.DoubleCover, D.projection y = D.projection x ↔ ∃! z, y = D.inl z * x

end Langlands.Endoscopy.Cover
