import Langlands.Cohomology.ArtinComparison.ComplexAnalyticModuleCohomologyExact
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistIteration
import Langlands.Cohomology.ArtinComparison.SheafTensorScalar
import Langlands.Cohomology.RightDerivedAdditive
import Langlands.Cohomology.RightDerivedLinear

/-! # Scalar combinations of analytic twist maps on cohomology -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

attribute [local implicit_reducible] TopCat.Sheaf complexRingedSpace
  Stacks.SheafOfModules.Tensor.ringSheaf

private abbrev holomorphicModules (Y : Over (Spec (.of ℂ))) :=
  SheafOfModules.{0} (complexHolomorphicRings Y)

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "T[" n ", " m "]" => complexProjectiveAnalyticTwistIteration n m

/-- The constant holomorphic section of the structure sheaf on the whole space. -/
abbrev holomorphicConstant (Y : Over (Spec (.of ℂ))) (a : ℂ) :
    (structureSheafRing (complexRingedSpace Y)).obj.obj (op ⊤) :=
  algebraMap ℂ (complexHolomorphicSections Y ⊤) a

private abbrev constantSmul {Y : Over (Spec (.of ℂ))} (F : holomorphicModules Y) (a : ℂ) : F ⟶ F :=
  ringedSpaceSmulEnd (complexRingedSpace Y) F (holomorphicConstant Y a)

private instance (X : TopCat) : Linear ℂ (ModuleSheaf X ℂ) :=
  inferInstanceAs (Linear ℂ (Sheaf (Opens.grothendieckTopology X) (ModuleCat ℂ)))

private instance (X : TopCat) :
    (Langlands.Sheaf.CompactSupport.globalSections (X := X) (R := ℂ)).Linear ℂ where
  map_smul _ _ := rfl

private instance (X : TopCat) (q : ℕ) : (ordinaryCohomology X ℂ q).Linear ℂ := by
  unfold ordinaryCohomology
  infer_instance

private instance (X : TopCat) (q : ℕ) : (ordinaryCohomology X ℂ q).Additive := by
  unfold ordinaryCohomology
  infer_instance

private theorem complexAnalyticModuleToComplexSheaf_map_const
    (Y : Over (Spec (.of ℂ))) (F : holomorphicModules Y) (a : ℂ) :
    (complexAnalyticModuleToComplexSheaf Y).map (constantSmul F a) = a • 𝟙 _ := by
  apply Sheaf.hom_ext
  ext U x
  rfl

private theorem complexAnalyticModuleCohomology_map_sub_const
    (Y : Over (Spec (.of ℂ))) (q : ℕ) {F G : holomorphicModules Y} (f g : F ⟶ G) (a : ℂ) :
    (complexAnalyticModuleCohomology Y q).map (g - f ≫ constantSmul G a) =
      (complexAnalyticModuleCohomology Y q).map g - a • (complexAnalyticModuleCohomology Y q).map f := by
  let E := complexAnalyticModuleToComplexSheaf Y
  let H := ordinaryCohomology (complexPoints Y) ℂ q
  change H.map (E.map (g - f ≫ constantSmul G a)) = H.map (E.map g) - a • H.map (E.map f)
  rw [E.map_sub, E.map_comp, complexAnalyticModuleToComplexSheaf_map_const,
    Linear.comp_smul, Category.comp_id, H.map_sub, H.map_smul]

private theorem complexProjectiveAnalyticTwistIteration_map_sub_const
    (n m : ℕ) {F G : holomorphicModules (P n)} (f g : F ⟶ G) (a : ℂ) :
    T[n, m].map (g - f ≫ constantSmul G a) =
      T[n, m].map g - T[n, m].map f ≫ constantSmul (T[n, m].obj G) a := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih =>
    let L := complexProjectiveAnalyticTwistLine n 1
    let U := complexProjectiveAnalyticTwist n 1
    let O := (complexRingedSpace (P n)).sheaf
    have h : U.map (g - f ≫ constantSmul G a) =
        U.map g - U.map f ≫ constantSmul (U.obj G) a :=
      (sheafTensorScalar _ O L F G f g (holomorphicConstant (P n) a)).2
    change T[n, m].map (U.map (g - f ≫ constantSmul G a)) =
      T[n, m].map (U.map g) - T[n, m].map (U.map f) ≫ constantSmul (T[n, m].obj (U.obj G)) a
    rw [h, ih]

/-- The difference of sections `t - a • s` acts on the cohomology of iterated degree-one twists
as the difference of the corresponding maps with coefficient `a`. -/
def ProjectiveSpaceAnalyticPencilMapsStatement : Prop :=
  ∀ (n m q : ℕ) (F : holomorphicModules (P n))
    (s t : SheafOfModules.unit (complexHolomorphicRings (P n)) ⟶ complexProjectiveAnalyticTwistLine n 1)
    (a : ℂ),
    let X := complexRingedSpace (P n)
    let H := complexAnalyticModuleCohomology (P n) q
    H.map (T[n, m].map (sheafSectionMultiplication X (t - s ≫ constantSmul _ a) F)) =
      H.map (T[n, m].map (sheafSectionMultiplication X t F)) -
        a • H.map (T[n, m].map (sheafSectionMultiplication X s F))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem projectiveSpaceAnalyticPencilMaps : ProjectiveSpaceAnalyticPencilMapsStatement := by
  intro n m q F s t a
  dsimp only
  let X := complexRingedSpace (P n)
  let L := complexProjectiveAnalyticTwistLine n 1
  let u := SheafOfModules.unit (complexHolomorphicRings (P n))
  have hs : sheafSectionMultiplication X (t - s ≫ constantSmul L a) F =
      sheafSectionMultiplication X t F - sheafSectionMultiplication X s F ≫ constantSmul _ a := by
    let M := (complexAnalyticTensor (P n)).obj F
    let i : F ⟶ M.obj u := (SheafOfModules.tensorSheafUnitRightIso X F).inv
    have h : M.map (t - s ≫ constantSmul L a) =
        M.map t - M.map s ≫ constantSmul (M.obj L) a :=
      (sheafTensorScalar _ X.sheaf F u L s t (holomorphicConstant (P n) a)).1
    calc
      _ = i ≫ (M.map t - M.map s ≫ constantSmul (M.obj L) a) := congrArg (fun k => i ≫ k) h
      _ = _ := by
        change _ = i ≫ M.map t - (i ≫ M.map s) ≫ constantSmul (M.obj L) a
        rw [Preadditive.comp_sub, Category.assoc]
  rw [hs, complexProjectiveAnalyticTwistIteration_map_sub_const,
    complexAnalyticModuleCohomology_map_sub_const]

end Langlands.Cohomology.ArtinComparison
