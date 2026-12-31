import Langlands.Representation.CuspidalInduction.RootContraction

/-! The centralizer term in the strict filtration is common to the
whole apartment. The other generators are contracted by periods. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building Cover
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
    [TopologicalSpace (rationalPoints G)] [TopologicalSpace P.ReducedBuilding]
    (D : DepthGeometry (rationalPoints G) P.ReducedBuilding)
    (Z : P.CentralizerFiltration)
    (chart : ∀ x r, D.K (P.apartmentMap x) r = Z.moyPrasadPlus x r)
include chart

theorem chart_generation (r : ℝ≥0) :
    GeneratedOn (fun x => D.K x r) P.apartmentMap := by
  let M := ⨆ t > r, Z.image t
  have middle (t : ℝ≥0) (ht : t > r) : Z.image t ≤ M := le_iSup₂_of_le _ ht le_rfl
  refine ⟨M, fun x => ?_⟩
  have deep (t : ℝ≥0) (ht : t > r) : Z.moyPrasad x t ≤ D.K (P.apartmentMap x) r := by
    rw [chart]
    exact le_iSup₂_of_le _ ht le_rfl
  constructor
  · apply iSup₂_le
    intro t ht
    apply le_trans _ (deep t ht)
    rw [kp_weak]
    exact le_sup_left
  apply (chart x r).le.trans
  apply iSup₂_le
  intro t ht
  rw [kp_weak]
  refine sup_le (le_sup_of_le_left (middle t ht)) (le_sup_of_le_right ?_)
  refine iSup_le fun a u hu => Subgroup.subset_closure ⟨deep t ht ?_,
    root_small D Z chart x a t hu⟩
  rw [kp_weak]
  exact le_sup_of_le_right (le_iSup (fun i : relativeRoots P.i =>
    P.apartment.filtration x i.val t) a) hu

end CuspidalInduction
