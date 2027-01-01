import Langlands.Endoscopy.Cover.Levi.ReductionCoordinates
import Langlands.Endoscopy.Cover.Levi.ReductionInflation

/-! # The continuous homomorphism of signed double covers -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme AdmissibleSet
open scoped _root_.CategoryTheory.MonObj

universe u v w

/-- A genuine lift inducing the specified map on every signed presentation and
for every choice of compatible orbit representatives. -/
def CoverDatum.IsReductionLift {F K : Type u} [Field F] [Field K] [Algebra F K]
    [TopologicalSpace F] [TopologicalSpace K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w} [Finite R] [Finite A]
    (D : CoverDatum F K S R) (E : CoverDatum F K T A) (f : S ⟶ T)
    (π : Reduction D.toAdmissibleSet E.toAdmissibleSet) (g : D.DoubleCover →ₜ* E.DoubleCover) : Prop :=
  g.toMonoidHom.comp D.inl = E.inl ∧
  E.projection.comp g.toMonoidHom = (TorusLLC.pointsHom f).toMonoidHom.comp D.projection ∧
  ∀ r s, π.IsOrbitChoice r s → ∀ U, D.IsReductionCoordinates E π r s f U →
    ∀ ε x, g (D.toCover (ε, x)) = E.toCover (ε, U x)

/-- Descent, uniqueness with the signed formula, and pullback of genuine and
ordinary characters, including twists by ζ-data. -/
def ReductionLiftStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w} [Finite R] [Finite A]
    (D : CoverDatum F K S R) (E : CoverDatum F K T A) (f : S ⟶ T)
    (π : Reduction D.toAdmissibleSet E.toAdmissibleSet), IsTorus S.toGrp → D.IsReduction E f π →
    D.IsDoubleCover → E.IsDoubleCover → D.IsQuadraticReduction E π → (∃ χ, E.IsChi χ) →
    (∃! g, D.IsReductionLift E f π g) ∧
    ∀ g, D.IsReductionLift E f π g →
      (∀ θ : GenuineCharacter E.inl, ∃! φ : GenuineCharacter D.inl,
        φ.val = θ.val.comp g ∧ ∀ χ, E.IsChi χ → E.HasChiCharacter χ θ →
          D.HasChiCharacter (π.inflate χ) φ) ∧
      (∀ ζ ξ, E.IsZeta ζ → E.HasZetaCharacter ζ ξ →
        D.HasZetaCharacter (π.inflate ζ) (ξ.comp (TorusLLC.pointsHom f))) ∧
      ∀ χ ζ θ θ' ξ, E.HasChiCharacter χ θ → E.HasChiCharacter (χ * ζ) θ' →
        E.HasZetaCharacter ζ ξ → ∀ y, θ'.val (g y) = θ.val (g y) * ξ (TorusLLC.pointsHom f (D.projection y))

end Langlands.Endoscopy.Cover
