import Langlands.Representation.CuspidalInduction.FiniteCharacterTest
import Langlands.Representation.CuspidalInduction.Levels
import Langlands.Geometry.Building.KPLocalTorusCharacterFiltration

/-! Definition 2.4, torus part. Retain the connected parahoric at
positive depth. Use all characters over a splitting field and the
restriction of the valuation normalized on the original local field. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalField
open Langlands.LocalGalois.Separable
universe u
set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => UnramifiedClosure F
local notation "Ω" => SeparableClosure F
variable (T : CommGroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp)

theorem torus_intersection {r : ℝ≥0} (hr : 0 < r) :
    localTorusFiltration F T hT r =
      localTorusFiltration F T hT 0 ⊓ localGeometricCharacterCongruence F T r := by
  let D := localTorusSplittingData F T hT
  rw [localTorusFiltration_eq_of_splitting F D.L T hT D.splits,
    localTorusFiltrationAtSplitting_zero, localTorusFiltrationAtSplitting, ite_eq_right hr.ne']

variable (E : IntermediateField (UnramifiedClosure F) (SeparableClosure F))
    (split : IsSplitTorus (baseChanged (UnramifiedClosure F) E T.toGrp))

include split in
theorem torus_test {r : ℝ≥0} (hr : 0 < r) (t : rationalPoints T.toGrp) :
    t ∈ localTorusFiltration F T hT r ↔
      t ∈ localTorusFiltration F T hT 0 ∧
      ∀ χ : rationalCharacters (baseChanged K E T.toGrp), ((r : ℝ) : WithTop ℝ) ≤
        algebraicExtensionAddValuation F Ω (algebraMap E Ω
          ((rationalCharacterEval χ (rationalExtend K E T.toGrp t) : E) - 1)) := by
  rw [torus_intersection F T hT hr, Subgroup.mem_inf]
  exact and_congr_right fun _ =>
    tower_test T split (algebraicExtensionAddValuation F Ω) hr t

include split in
theorem torus_strict_test (r : ℝ≥0) (t : rationalPoints T.toGrp) :
    t ∈ (⨆ s > r, localTorusFiltration F T hT s) ↔
      t ∈ localTorusFiltration F T hT 0 ∧
      ∃ s > r, ∀ χ : rationalCharacters (baseChanged K E T.toGrp),
        ((s : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation F Ω (algebraMap E Ω
          ((rationalCharacterEval χ (rationalExtend K E T.toGrp t) : E) - 1)) := by
  rw [show t ∈ (⨆ s > r, localTorusFiltration F T hT s) ↔ ∃ s > r, t ∈ localTorusFiltration F T hT s from
    Levels.mem _ (localTorusFiltration_antitone F T hT) r t]
  constructor
  · rintro ⟨s,hs,ht⟩
    obtain ⟨z,test⟩ := (torus_test F T hT E split (lt_of_le_of_lt zero_le hs) t).mp ht
    exact ⟨z,s,hs,test⟩
  rintro ⟨z,s,hs,test⟩
  exact ⟨s,hs,(torus_test F T hT E split (lt_of_le_of_lt zero_le hs) t).mpr ⟨z,test⟩⟩

end CuspidalInduction.OrdinaryDepth
