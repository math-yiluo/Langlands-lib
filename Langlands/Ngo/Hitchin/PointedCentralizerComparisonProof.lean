import Langlands.Ngo.Hitchin.PointedCentralizerComparison
import Langlands.GroupScheme.AffineBaseChangeCoherence

/-! # Pulling the regular centralizer back to the pointed family -/

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

/-- Restrict the comparison of families to the pointed source and the
regular target, and pull back the coefficient group along the parameters. -/
theorem pointedCentralizerComparison : PointedCentralizerComparisonStatement.{u} := by
  intro B₀ B X₀ X _ _ A₀ A C₀ T C a₀ a p s t h rs₀ rs r hr π x S D c c₀ g j
  let f : S.left ⟶ (regularBase X rs a).left := forgetToRegular X rs a π (fixedMark X x A)
  have hf : f ≫ (regularInclusion X rs a).left = j.left := by
    change forgetToRegular X rs a π (fixedMark X x A) ≫ (genericallyRegular X rs a).ι = _
    rw [forgetToRegular, Category.assoc, Scheme.homOfLE_ι]
    rfl
  have hg : g ≫ (regularInclusion X₀ rs₀ a₀).left = j.left ≫ s := by
    change (f ≫ r) ≫ (regularInclusion X₀ rs₀ a₀).left = _
    rw [Category.assoc, hr, ← Category.assoc, hf]
  have outer := (family_isPullback X j).paste_horiz h.cartesian
  rw [← hg] at outer
  have right := family_isPullback X₀ (regularInclusion X₀ rs₀ a₀)
  obtain ⟨u, hu, hv⟩ := right.exists_lift (((Over.pullback X.hom).map j).left ≫ t)
    (projection X S ≫ g) (by rw [outer.w, Category.assoc])
  have hc : ComparesParameters c₀ c p g u := by
    refine ⟨IsPullback.of_right ?_ hv right, ?_⟩
    · rw [hu]
      exact outer
    · change (((Over.pullback X.hom).map j).left ≫ a.left) ≫ p =
        u ≫ ((Over.pullback X₀.hom).map (regularInclusion X₀ rs₀ a₀)).left ≫ a₀.left
      rw [Category.assoc, h.parameter_eq, ← Category.assoc u, hu, Category.assoc]
  refine ⟨u, ⟨hu, hc, ?_⟩, ?_⟩
  · intro J₀ J e
    exact ⟨(CommGroupScheme.baseChange c.left).mapIso e ≪≫
      ((CommGroupScheme.baseChangeCompAlong p c.left _ rfl).app J₀).symm ≪≫
      (CommGroupScheme.baseChangeCompAlong c₀.left u _ hc.parameter_eq).app J₀⟩
  · rintro v ⟨h₁, h₂, _⟩
    exact right.hom_ext (h₁.trans hu.symm) (h₂.cartesian.w.trans hv.symm)

end Langlands.Ngo.Hitchin
