import Langlands.Cohomology.AnalyticSectionCoordinates
import Langlands.Cohomology.CompactSectionLifting
import Langlands.Sheaf.RestrictScalarsSheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Coinduce
import WeilConjectures.CategoryTheory.Sites.SheafComposeMonoidal

/-! # Lifting to finite rows of analytic sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace
open Langlands.Cohomology.OpenMayerVietoris
open Stacks.SheafOfModules

namespace Langlands.Cohomology

variable {X : TopCat.{0}}
variable {O : Sheaf (Opens.grothendieckTopology (X : Type)) CommRingCat.{0}}
variable {ι : Type} [Fintype ι] {e : X → ι → ℂ}
variable (C : AnalyticSectionCoordinates O e)

local notation "Rings" => LocallyFreeRank.toRingSheaf X O

/-- Regard an analytic sheaf of modules as a sheaf of complex vector spaces
by the action of the constant functions. -/
def analyticModuleToComplexSheaf : SheafOfModules.{0} Rings ⥤
    Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) :=
  SheafOfModules.forgetToSheafModuleCat Rings (op (⊤ : Opens X)) isTerminalTop.op ⋙
    Langlands.Sheaf.RestrictScalarsSheaf.functor
      (X := X) (L := O.obj.obj (op (⊤ : Opens X))) (C.ofComplex (⊤ : Opens X))

set_option backward.isDefEq.respectTransparency false in
/-- On each open, a complex scalar acts through its constant analytic section. -/
theorem analyticModuleToComplexSheaf_smul (M : SheafOfModules.{0} Rings) (U : Opens X)
    (z : ℂ) (s : ((analyticModuleToComplexSheaf C).obj M).obj.obj (op U)) :
    (z • s : ((analyticModuleToComplexSheaf C).obj M).obj.obj (op U)) =
      (show (Rings).obj.obj (op U) from C.ofComplex U z) • (show M.val.obj (op U) from s) := by
  change (show (Rings).obj.obj (op U) from
    O.obj.map (isTerminalTop.from U).op (C.ofComplex ⊤ z)) •
    (show M.val.obj (op U) from s) = _
  rw [C.res_ofComplex]

instance analyticModuleToComplexSheaf_additive : (analyticModuleToComplexSheaf C).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    ext U s
    rfl

private abbrev forgetComplex (X : TopCat.{0}) :
    Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) ⥤
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat ℂ) AddCommGrpCat)

local instance (X : TopCat.{0}) : (forgetComplex X).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    ext U s
    rfl

local instance (X : TopCat.{0}) : PreservesFiniteLimits (forgetComplex X) := by
  have : PreservesFiniteLimits (forgetComplex X ⋙ sheafToPresheaf _ AddCommGrpCat) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _ ⋙
      (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj (forget₂ (ModuleCat ℂ) AddCommGrpCat)))
  exact preservesFiniteLimits_of_reflects_of_preserves (forgetComplex X)
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})

local instance (X : TopCat.{0}) : PreservesFiniteColimits (forgetComplex X) := by
  have := (Sheaf.forget₂CoinduceAdj (Opens.grothendieckTopology X) ℂ).isLeftAdjoint
  infer_instance

instance analyticModuleToComplexSheaf_preservesHomology :
    (analyticModuleToComplexSheaf C).PreservesHomology := by
  apply ((Functor.exact_tfae (analyticModuleToComplexSheaf C)).out 2 3).mp
  intro S hS
  exact ((S.map (analyticModuleToComplexSheaf C)).exact_map_iff_of_faithful
    (forgetComplex X)).mp ((exact_iff_toSheaf_exact Rings S).mpr hS)

/-- The sheaf of complex vector spaces associated to a module on the slice
over an open, expressed on the corresponding open subspace. -/
abbrev analyticSliceModuleToComplexSheaf (G : Opens X) :
    SheafOfModules.{0} ((Rings).over G) ⥤
      Sheaf (Opens.grothendieckTopology G) (ModuleCat.{0} ℂ) :=
  (G.sheafOfModulesEquivOver Rings).functor ⋙ analyticModuleToComplexSheaf (C.restrict G)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the kernel of a generating row has degree-one vanishing near `K`,
then every section on a neighborhood of `K` in the domain of the row is a
combination of that row after shrinking. -/
theorem exists_freeToOver_coefficients_of_vanishesNear
    (M : SheafOfModules.{0} Rings) {G W : Opens X} (hWG : W ≤ G)
    {m : Type} [Fintype m] (u : m → ToType (M.val.obj (op G)))
    [Epi (freeToOver M u)] {K : Set X} (hKW : K ⊆ (W : Set X))
    (I : InjectiveResolution ((analyticSliceModuleToComplexSheaf C G).obj (kernel (freeToOver M u))))
    (hK : CohomologyVanishesNear I 1 (Subtype.val ⁻¹' K))
    (s : ToType (M.val.obj (op W))) :
    ∃ (V : Opens X) (hVW : V ≤ W), K ⊆ (V : Set X) ∧
      ∃ c : m → ToType ((Rings).obj.obj (op V)),
        res M (homOfLE hVW) s = ∑ j, c j • res M (homOfLE (hVW.trans hWG)) (u j) := by
  classical
  let F := analyticSliceModuleToComplexSheaf C G
  let E := analyticModuleToComplexSheaf (C.restrict G)
  let D := (G.sheafOfModulesEquivOver Rings).functor
  let f := freeToOver M u
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f)
    (inferInstanceAs (Mono (kernel.ι f))) (inferInstanceAs (Epi (freeToOver M u)))
  have : E.Additive := analyticModuleToComplexSheaf_additive (C.restrict G)
  have : E.PreservesHomology := analyticModuleToComplexSheaf_preservesHomology (C.restrict G)
  have hElim : PreservesFiniteLimits E := Functor.preservesFiniteLimits_of_preservesHomology E
  have hEcolim : PreservesFiniteColimits E := Functor.preservesFiniteColimits_of_preservesHomology E
  have hEzero : E.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive E
  have : D.IsEquivalence := inferInstanceAs (G.sheafOfModulesEquivOver Rings).functor.IsEquivalence
  have : PreservesFiniteLimits F := @comp_preservesFiniteLimits _ _ _ _ _ _ D E inferInstance hElim
  have : PreservesFiniteColimits F :=
    @comp_preservesFiniteColimits _ _ _ _ _ _ D E inferInstance hEcolim
  have : F.PreservesZeroMorphisms := by
    change (D ⋙ E).PreservesZeroMorphisms
    exact ⟨fun X Y => by rw [Functor.comp_map, D.map_zero, hEzero.map_zero]⟩
  have hS' := hS.map_of_exact F
  let W₀ := G.overEquivalence.functor.obj (Over.mk (homOfLE hWG))
  let W₁ := G.overEquivalence.inverse.obj W₀
  have hW₁ : W₁.left ≤ W :=
    leOfHom ((G.overEquivalence.unitIso.app (Over.mk (homOfLE hWG))).inv.left)
  let s₀ : (F.obj S.X₃).obj.obj (op W₀) := res M (homOfLE hW₁) s
  obtain ⟨V₀, hV₀W₀, hKV₀, a, ha⟩ :=
    exists_section_lift_of_vanishesNear (X := TopCat.of G) (R := ℂ)
      hS' I hK (U := W₀) (fun _ hx => hKW hx) s₀
  let Z := G.overEquivalence.inverse.obj V₀
  let V := Z.left
  have hV₁ : V ≤ W₁.left :=
    leOfHom ((G.overEquivalence.inverse.map (homOfLE hV₀W₀)).left)
  have hVW : V ≤ W := hV₁.trans hW₁
  have hKV : K ⊆ (V : Set X) := by
    intro x hx
    let y : G := ⟨x, hWG (hKW hx)⟩
    exact ⟨y, hKV₀ hx, rfl⟩
  have hZ : Z.hom = homOfLE (hVW.trans hWG) := Subsingleton.elim _ _
  change f.val.app (op (Over.mk Z.hom)) a =
    res M (homOfLE hV₁) (res M (homOfLE hW₁) s) at ha
  have heq : res M (homOfLE hV₁) (res M (homOfLE hW₁) s) =
      res M (homOfLE hVW) s :=
    (res_res M (homOfLE hW₁) (homOfLE hV₁) s).trans
      (congrArg (fun h => res M h s) (Subsingleton.elim _ _))
  let c := coords (R := Rings) (ι := m) Z.hom a
  have hc : ofCoords (R := Rings) Z.hom c = a := ofCoords_coords (R := Rings) Z.hom a
  refine ⟨V, hVW, hKV, c, ?_⟩
  calc
    res M (homOfLE hVW) s = f.val.app (op (Over.mk Z.hom)) (ofCoords (R := Rings) Z.hom c) := by
      rw [hc, ha, heq]
    _ = ∑ j, c j • res M Z.hom (u j) := freeToOver_app_ofCoords M u Z.hom c
    _ = _ := Finset.sum_congr rfl fun j _ => congrArg (fun g => c j • res M g (u j)) hZ

end Langlands.Cohomology
