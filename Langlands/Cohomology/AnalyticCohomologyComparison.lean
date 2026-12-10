import Langlands.Cohomology.AnalyticGraphCoherence
import Langlands.Cohomology.CompactCohomologyEmbeddings
import Langlands.Cohomology.ComplexSectionLifting

/-! # Complex coefficients under analytic restriction and direct image -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace Topology

namespace Langlands.Cohomology

section OpenRestriction

variable {X : TopCat.{0}} {ι : Type} [Fintype ι] {e : X → ι → ℂ}
  {O : X.Sheaf CommRingCat.{0}} (C : AnalyticSectionCoordinates O e)

local notation "R" => LocallyFreeRank.toRingSheaf X O

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Passage to complex coefficients commutes with restriction to an open. -/
def analyticModuleToComplexSheaf_openRestrictionIso
    (M : SheafOfModules.{0} R) (G : Opens X) :
    (analyticSliceModuleToComplexSheaf C G).obj (M.over G) ≅
      (OpenRestriction.restrict ℂ G).obj ((analyticModuleToComplexSheaf C).obj M) := by
  let F := (G.sheafOfModulesEquivOver R).functor.obj (M.over G)
  let lhs := (analyticModuleToComplexSheaf (C.restrict G)).obj F
  let rhs := (OpenRestriction.restrict ℂ G).obj ((analyticModuleToComplexSheaf C).obj M)
  change lhs ≅ rhs
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun U => ?_) ?_)
  · let W := G.isOpenEmbedding.functor.obj U.unop
    have hc (z : ℂ) : (C.restrict G).ofComplex U.unop z = C.ofComplex W z := by
      apply C.eval_injective W
      funext x
      obtain ⟨y, hy, he⟩ := x.property
      have hxy : (⟨y.val, ⟨y, hy, rfl⟩⟩ : W) = x := Subtype.ext he
      subst x
      change (C.restrict G).eval _ ((C.restrict G).ofComplex U.unop z) ⟨y, hy⟩ =
        C.eval W (C.ofComplex W z) _
      rw [AnalyticSectionCoordinates.eval_ofComplex, C.eval_ofComplex]
    let f : lhs.obj.obj U ≃ₗ[ℂ] rhs.obj.obj U :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun z s => by
          change (z • s : lhs.obj.obj U) =
            (z • (show rhs.obj.obj U from s) : rhs.obj.obj U)
          rw [show (z • s : lhs.obj.obj U) = _ from
            analyticModuleToComplexSheaf_smul (C.restrict G) F U.unop z s]
          rw [show (z • (show rhs.obj.obj U from s) : rhs.obj.obj U) = _ from
            analyticModuleToComplexSheaf_smul C M W z s]
          change (C.restrict G).ofComplex U.unop z • (show M.val.obj (op W) from s) =
            C.ofComplex W z • (show M.val.obj (op W) from s)
          rw [hc] }
    exact f.toModuleIso
  · intro U V i
    ext s
    rfl

end OpenRestriction

namespace AnalyticGraph

variable {X Y : TopCat.{0}} {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
  {e : X → ι → ℂ} {d : Y → η → ℂ} {O : X.Sheaf CommRingCat.{0}}
  {A : Y.Sheaf CommRingCat.{0}} (G : AnalyticGraph (κ := κ) e d)
  (C : AnalyticSectionCoordinates O e) (D : AnalyticSectionCoordinates A d)

include C D in
/-- In the ambient chart, the graph map is an embedding. -/
theorem isEmbedding_map : IsEmbedding G.map := by
  apply IsEmbedding.of_comp G.map.hom.continuous
    (G.base.continuous.comp D.isOpenEmbedding.continuous)
  have he : (G.base ∘ d) ∘ G.map = e := funext G.base_apply_map
  rw [he]
  exact C.isOpenEmbedding.isEmbedding

set_option backward.isDefEq.respectTransparency false in
/-- Direct image along the graph commutes with passage to complex coefficients. -/
def analyticModuleToComplexSheaf_modulePushforwardIso
    (M : SheafOfModules.{0} (LocallyFreeRank.toRingSheaf X O)) :
    (analyticModuleToComplexSheaf D).obj (G.modulePushforward C D M) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) G.map).obj
        ((analyticModuleToComplexSheaf C).obj M) := by
  let N := G.modulePushforward C D M
  let lhs := (analyticModuleToComplexSheaf D).obj N
  let rhs := (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) G.map).obj
    ((analyticModuleToComplexSheaf C).obj M)
  change lhs ≅ rhs
  refine ObjectProperty.isoMk _ (NatIso.ofComponents (fun U => ?_) ?_)
  · let f : lhs.obj.obj U ≃ₗ[ℂ] rhs.obj.obj U :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun z s => by
          change (z • s : lhs.obj.obj U) =
            (z • (show rhs.obj.obj U from s) : rhs.obj.obj U)
          rw [show (z • s : lhs.obj.obj U) = _ from analyticModuleToComplexSheaf_smul D N U.unop z s]
          rw [show (z • (show rhs.obj.obj U from s) : rhs.obj.obj U) = _ from
            analyticModuleToComplexSheaf_smul C M (G.preimage U.unop) z s]
          change G.restrictSection C D U.unop (D.ofComplex U.unop z) •
            (show M.val.obj (op (G.preimage U.unop)) from s) = _
          rw [G.restrictSection_ofComplex] }
    exact f.toModuleIso
  · intro U V i
    ext s
    rfl

end AnalyticGraph

/-- An isomorphism of coefficient objects changes only the augmentation of a resolution. -/
def retargetInjectiveResolution {X : TopCat.{0}} {F F' : X.Sheaf (ModuleCat.{0} ℂ)}
    (I : InjectiveResolution F) (e : F' ≅ F) : InjectiveResolution F' where
  cocomplex := I.cocomplex
  injective := I.injective
  ι := (CochainComplex.single₀ _).map e.hom ≫ I.ι

end Langlands.Cohomology
