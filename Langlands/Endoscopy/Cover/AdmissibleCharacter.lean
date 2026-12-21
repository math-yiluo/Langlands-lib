import Langlands.Endoscopy.Cover.DoubleCover

/-! # Characters of the double cover associated to χ-data -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R) [TopologicalSpace F] [TopologicalSpace K]

/-- The value of the genuine character on a signed lift, including asymmetric factors. -/
def HasChiCharacter (χ : R → Kˣ → ℂˣ) (θ : GenuineCharacter D.inl) : Prop :=
  ∀ p : D.SignedLift, θ.val (D.toCover p) = (p.1 : ℂˣ) * D.orbitProduct χ p.2

/-- Evaluation of the ordinary character of the torus attached to ζ-data. -/
def HasZetaCharacter (ζ : R → Kˣ → ℂˣ) (ξ : Lie.AffinePoints T.toGrp F →ₜ* ℂˣ) : Prop :=
  ∀ x : D.lifts, ξ (D.forgetLift x) = D.orbitProduct ζ x

/-- Descent of characters, quotient of two sets of χ-data and the effect of twisting. -/
def CharacterFormulas : Prop :=
  (∀ χ, D.IsChi χ → D.IsContinuous χ → ∃! θ, D.HasChiCharacter χ θ) ∧
  (∀ ζ, D.IsZeta ζ → D.IsContinuous ζ → ∃! ξ, D.HasZetaCharacter ζ ξ) ∧
  (∀ χ χ', D.IsChi χ → D.IsContinuous χ → D.IsChi χ' → D.IsContinuous χ' →
    D.IsZeta (χ' / χ) ∧ D.IsContinuous (χ' / χ)) ∧
  (∀ χ ζ, D.IsChi χ → D.IsContinuous χ → D.IsZeta ζ → D.IsContinuous ζ →
    D.IsChi (χ * ζ) ∧ D.IsContinuous (χ * ζ) ∧
    ∀ θ θ' ξ, D.HasChiCharacter χ θ → D.HasChiCharacter (χ * ζ) θ' →
      D.HasZetaCharacter ζ ξ → ∀ y, θ'.val y = θ.val y * ξ (D.projection y))

end CoverDatum

/-- Genuine characters from χ-data and their transformation under ζ-data. -/
def AdmissibleCharacterStatement : Prop :=
  ∀ (k L : Type u) [NontriviallyNormedField k] [CharZero k] [LocallyCompactSpace k]
    [NormedField L] [NormedAlgebra k L] [FiniteDimensional k L] [IsGalois k L]
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (_ : IsTorus S.toGrp)
    (_ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj S).toGrp)
    (A : Type v) [Finite A] (B : CoverDatum k L S A), B.CharacterFormulas

end Langlands.Endoscopy.Cover
