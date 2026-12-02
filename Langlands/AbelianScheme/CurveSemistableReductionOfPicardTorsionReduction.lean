import Langlands.AbelianScheme.CurveSemistableReductionOfPicardTorsionStatement
import Langlands.AbelianScheme.MinimalRegularModelExistenceStatement
import Langlands.AbelianScheme.MinimalRegularModelSemistableOfPicardTorsionStatement
import Langlands.AbelianScheme.PointedGenusZeroSemistableModelStatement

/-! # Semistable reduction of pointed curves with full `ℓ`-torsion from minimal models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The underlying scheme of a regular proper model has normal stalks: the local rings of a
regular scheme are regular local rings, hence integrally closed domains. -/
theorem IsRegularProperModel.hasNormalStalks {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] {C X : Scheme.{u}} {c : C ⟶ Spec (.of K)} {x : X ⟶ Spec (.of R)}
    {i : C ⟶ X} (h : IsRegularProperModel c x i) :
    Langlands.AlgebraicGeometry.HasNormalStalks X := by
  have : AlgebraicGeometry.IsRegular X := h.1
  exact fun y => ⟨inferInstance, AlgebraicGeometry.IsRegular.isIntegrallyClosed_stalk y⟩

/-- The existence of minimal regular models, semistable reduction in genus zero and the
semistability of minimal regular models of pointed curves of positive genus with full
`ℓ`-torsion in the Picard group give `CurveSemistableReductionOfPicardTorsionStatement`. -/
def CurveSemistableReductionOfPicardTorsionReductionStatement : Prop :=
  MinimalRegularModelExistenceStatement.{u} → PointedGenusZeroSemistableModelStatement.{u} →
    MinimalRegularModelSemistableOfPicardTorsionStatement.{u} →
      CurveSemistableReductionOfPicardTorsionStatement.{u}

/-- In genus zero the model is the one of `PointedGenusZeroSemistableModelStatement`; in
positive genus it is a minimal regular model, which is semistable and, being regular, has
normal stalks. -/
theorem curveSemistableReductionOfPicardTorsionReduction :
    CurveSemistableReductionOfPicardTorsionReductionStatement.{u} := by
  intro hM h0 hS R K _ _ _ _ _ _ C c ℓ hc hℓ hℓk hbound hpt hφ
  rcases Nat.eq_zero_or_pos c.genus with hg | hg
  · exact h0 R K C c hc hg hpt
  · obtain ⟨X, x, i, hmin⟩ := hM R K C c hc
    exact ⟨X, x, i, hS R K C c ℓ hc hg hℓ hℓk hbound hpt hφ X x i hmin,
      hmin.1.hasNormalStalks, hmin.1.2.2.2⟩

end Langlands.AbelianScheme
