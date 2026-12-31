import Langlands.Geometry.Building.FieldIsoCharacterCongruence
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! Pull the geometric character condition back to any intermediate
splitting field. The valuation on that field is the restriction of
the same additive valuation, with no renormalization. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalField
universe u
set_option backward.isDefEq.respectTransparency false

variable {K E Ω : Type u} [Field K] [Field E] [Field Ω]

theorem split_test [Algebra E Ω] (T : CommGroupScheme (Spec (CommRingCat.of E)))
    (split : IsSplitTorus T.toGrp) (ω : AddValuation Ω (WithTop ℝ))
    {r : ℝ≥0} (hr : 0 < r) (t : rationalPoints T.toGrp) :
    rationalExtend E Ω T.toGrp t ∈ characterCongruence ω (baseChanged E Ω T.toGrp) r ↔
      ∀ χ : rationalCharacters T.toGrp, ((r : ℝ) : WithTop ℝ) ≤
        ω (algebraMap E Ω ((rationalCharacterEval χ t : E) - 1)) := by
  have onto : Function.Surjective
      (rationalCharacters.baseChange (baseMap E Ω) (G := T.toGrp)) :=
    (split.characterLattice_baseChange_bijective (baseMap E Ω) T).surjective
  rw [mem_characterCongruence, onto.forall]
  apply forall_congr'
  intro χ
  rw [mem_addValuationUnitFiltration_of_pos _ hr, rationalCharacterEval_extend,
    map_sub (algebraMap E Ω), map_one (algebraMap E Ω)]
  rfl

theorem tower_test [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω]
    (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (split : IsSplitTorus (baseChanged K E T.toGrp)) (ω : AddValuation Ω (WithTop ℝ))
    {r : ℝ≥0} (hr : 0 < r) (t : rationalPoints T.toGrp) :
    t ∈ extendedCharacterCongruence K Ω ω T.toGrp r ↔
      ∀ χ : rationalCharacters (baseChanged K E T.toGrp), ((r : ℝ) : WithTop ℝ) ≤
        ω (algebraMap E Ω ((rationalCharacterEval χ (rationalExtend K E T.toGrp t) : E) - 1)) := by
  let S := (CommGroupScheme.baseChange (baseMap K E)).obj T
  refine Iff.trans ?_ (split_test S split ω hr (rationalExtend K E T.toGrp t))
  exact ⟨fun h => rationalExtend_rationalExtend_mem_characterCongruence_of_tower
      K E Ω T.toGrp r ω h,
    fun h => rationalExtend_mem_characterCongruence_of_tower K E Ω T.toGrp r ω h⟩

end CuspidalInduction.OrdinaryDepth
