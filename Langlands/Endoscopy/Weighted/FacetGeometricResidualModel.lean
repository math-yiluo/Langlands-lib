import Langlands.Endoscopy.Weighted.FacetGeometricSplitRank
import Langlands.GroupScheme.IntegralModel.LocalFieldSplitRank

/-! # The residual split rank comparison from a smooth integral model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false

/-- Under the one-chart hypotheses, for every grading descending a standard geometric grading,
the chart group has a smooth model over the valuation ring of the local field whose special
fibre has split rank over the residue field at least the split rank of the identity component
of the fixed group. -/
def GeometricResidualModelStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ Γ : GeometricGrading t v w, Γ.Standard → ∀ {M : Residual t v} (L : M.Grading),
      L.Descends Γ → ∃ 𝒢 : LocalFieldIntegralModel F C.G, 𝒢.IsSmooth ∧
        splitRank (identityComponent L.C) ≤ splitRank 𝒢.specialFibre

/-- The residual split rank comparison follows from a smooth model whose special fibre has split
rank at least that of the identity component of the fixed group: split tori of the special fibre
of a smooth model lift over the Henselian valuation ring to the chart group. -/
theorem geometricResidualSplitRank_of_model
    (h : GeometricResidualModelStatement.{i,x,y,r,u}) :
    GeometricResidualSplitRankStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hCw htC htv hv Γ hΓ M L hL
  obtain ⟨𝒢, h𝒢, hle⟩ := h hp hr hCw htC htv hv Γ hΓ L hL
  exact hle.trans (LocalFieldIntegralModel.splitRank_specialFibre_le 𝒢 h𝒢)

end Langlands.Endoscopy.Weighted.Facet
