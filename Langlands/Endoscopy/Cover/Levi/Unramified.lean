import Langlands.Endoscopy.Cover.AdmissibleCharacter

/-! # Unramified χ-data and the canonical splitting on points -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u v

namespace CoverDatum

variable {F K : Type u} [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

/-- The pair field has a uniformizer that is also a uniformizer of the index field.
The absolute value on the splitting field is used for both fields. -/
def SharedUniformizer (a : R) (π : Kˣ) : Prop :=
  π ∈ D.pairUnits a ∧ ‖(π : K)‖ < 1 ∧
  ∀ x ∈ D.fieldUnits a, ∃ n : ℤ, ‖(x : K)‖ = ‖(π : K)‖ ^ n

/-- The unramified quadratic character on each symmetric index and the trivial
character on each asymmetric index, specified only on the fields of definition. -/
def IsUnramifiedChi (χ : R → Kˣ → ℂˣ) : Prop :=
  D.IsChi χ ∧ D.IsContinuous χ ∧
  ∀ a, ∀ x ∈ D.fieldUnits a, (¬ D.Symmetric a ∨ ‖(x : K)‖ = 1) → χ a x = 1

end CoverDatum

/-- Kaletha, Remarks 3.4.10, 3.6.1(1), 3.6.3(3) and 3.6.5, on the point side.
The norm restriction of some χ-data and the general torus cover laws are inputs. -/
def UnramifiedChiStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
    (D : CoverDatum F K T R), D.IsDoubleCover → D.CharacterFormulas →
    (∃ χ, D.IsChi χ) → (∀ a, D.Symmetric a → ∃ π, D.SharedUniformizer a π) →
    (∃ χ, D.IsUnramifiedChi χ) ∧
    (∀ χ χ', D.IsUnramifiedChi χ → D.IsUnramifiedChi χ' →
      ∀ a, ∀ x ∈ D.fieldUnits a, χ a x = χ' a x) ∧
    (∀ χ, D.IsUnramifiedChi χ → ∀ a, D.Symmetric a → ∀ π, D.SharedUniformizer a π →
      ∀ x ∈ D.fieldUnits a, ∀ n : ℤ, ‖(x : K)‖ = ‖(π : K)‖ ^ n → χ a x = (-1 : ℂˣ) ^ n) ∧
    ∃! θ : GenuineCharacter D.inl,
      (∀ χ, D.IsUnramifiedChi χ → D.HasChiCharacter χ θ) ∧
      (∀ y, θ.val y ^ 2 = 1) ∧
      (∃! s : Lie.AffinePoints T.toGrp F →ₜ* D.DoubleCover,
        ∀ x, D.projection (s x) = x ∧ θ.val (s x) = 1) ∧
      ∃! e : D.DoubleCover ≃ₜ* (Lie.AffinePoints T.toGrp F × rootsOfUnity 2 ℂ),
        (∀ y, (e y).1 = D.projection y ∧ ((e y).2 : ℂˣ) = θ.val y) ∧
        ∀ z, e (D.inl z) = (1, z)

end Langlands.Endoscopy.Cover
