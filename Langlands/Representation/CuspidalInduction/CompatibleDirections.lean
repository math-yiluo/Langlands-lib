import Langlands.Representation.CuspidalInduction.OrderedSector
/-! Arbitrary generic choices on the same flat give compatible
decompositions. For an inclusion of flats, use the two-stage
factorization with exactly the intervening middle intersection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
    {Z : P.CentralizerFiltration} (A : RootData Z)
variable (blocks_order : BlocksOrdered P)
theorem middle_mono {v w : TranslationSpace P.i} (p : parallel (P := P) v w) :
    middle P.i v ≤ middle P.i w :=
  sup_le_sup le_rfl (iSup₂_le fun a ha => generator P.i _ w a (p a ha))

open Langlands.Parahoric
variable {x : P.Apartment} {r : ℝ≥0} {v w : TranslationSpace P.i}

theorem parallel.neg (p : parallel (P := P) v w) : parallel (P := P) v (-w) :=
  fun a ha => by rw [map_neg,p a ha,neg_zero]

theorem same_zero (p : parallel (P := P) v w) (q : parallel (P := P) w v) :
    middle P.i v = middle P.i w :=
  le_antisymm (middle_mono p) (middle_mono q)

theorem signs_cover (p : parallel (P := P) v w) (K : Subgroup (rationalPoints G)) :
    coversRoots P w K (positive P.i v ⊓ K) (positive P.i (-v) ⊓ K) := by
  intro a ha
  rcases lt_or_gt_of_ne (show rootForm P.i a v ≠ 0 from
    fun e => ha.ne' (p a e)) with neg|pos
  · exact Or.inr (inf_le_inf_right _ (generator P.i (0 < ·) (-v) a (by simpa using neg)))
  exact Or.inl (inf_le_inf_right _ (generator P.i (0 < ·) v a pos))

include A blocks_order in
theorem same_compat (x : P.Apartment) (r : ℝ≥0)
    (p : parallel (P := P) v w) (q : parallel (P := P) w v) :
    let K := Z.moyPrasadPlus x r
    CompatibleGroups (positive P.i v ⊓ K) (positive P.i (-v) ⊓ K)
      (positive P.i w ⊓ K) (positive P.i (-w) ⊓ K) :=
  ⟨strict_sector A blocks_order x r v (signs_cover q _),strict_sector A blocks_order x r (-v) (signs_cover q.neg _),
    strict_sector A blocks_order x r w (signs_cover p _),strict_sector A blocks_order x r (-w) (signs_cover p.neg _)⟩

theorem stages_cover (P : ParahoricBuildingData G) (v w : TranslationSpace P.i)
    (K : Subgroup (rationalPoints G)) :
    let J := middle P.i w ⊓ K
    coversRoots P v K
      ((positive P.i w ⊓ K) ⊔ (positive P.i v ⊓ J))
      ((positive P.i (-w) ⊓ K) ⊔ (positive P.i (-v) ⊓ J)) := by
  intro J a ha
  rcases lt_trichotomy (rootForm P.i a w) 0 with neg|e|pos
  · exact Or.inr (le_sup_of_le_left (inf_le_inf_right _
      (generator P.i (0 < ·) (-w) a (by simpa using neg))))
  · left
    apply le_sup_of_le_right
    exact le_inf (inf_le_left.trans (generator P.i (0 < ·) v a ha))
      (inf_le_inf_right _ (le_sup_of_le_right (generator P.i (· = 0) w a e)))
  exact Or.inl (le_sup_of_le_left (inf_le_inf_right _ (generator P.i (0 < ·) w a pos)))

include A blocks_order in
theorem staged_compat (x : P.Apartment) (r : ℝ≥0) (p : parallel (P := P) v w) :
    let K := Z.moyPrasadPlus x r
    let J := middle P.i w ⊓ K
    CompatibleGroups (positive P.i v ⊓ K) (positive P.i (-v) ⊓ K)
      ((positive P.i w ⊓ K) ⊔ (positive P.i v ⊓ J))
      ((positive P.i (-w) ⊓ K) ⊔ (positive P.i (-v) ⊓ J)) := by
  intro K J
  refine ⟨strict_sector A blocks_order x r v (stages_cover P v w K),?_,?_,?_⟩
  · apply swap_factors
    have cut := stages_cover P (-v) (-w) K
    simp only [neg_neg,middle,zero_neg] at cut
    exact strict_sector A blocks_order x r (-v) cut
  · apply factors_left _ (inf_le_inf_left _ (show J ≤ K from inf_le_right))
      (strict_sector A blocks_order x r w (signs_cover p K))
    exact fun g hg => (A.normalizes w g hg.2.1).inf (MovesGroup.same hg.2.2)
  apply factors_right _ (inf_le_inf_left _ (show J ≤ K from inf_le_right))
    (strict_sector A blocks_order x r (-w) (signs_cover p.neg K))
  exact fun g hg => (A.normalizes_opposite w g hg.2.1).inf (MovesGroup.same hg.2.2)

end CuspidalInduction.RootMotion
