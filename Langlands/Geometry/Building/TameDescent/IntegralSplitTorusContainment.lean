import Langlands.Geometry.Building.UnramifiedUnitFixedNeutralTorus
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.GroupScheme.IntegralModel.HenselianTransporter
import Langlands.GroupScheme.Rational.MaximalSplitTorusExtension
import Langlands.GroupScheme.Torus.FieldHomExtension
import Langlands.GroupScheme.Torus.HenselianSplitTorusConjugacy

/-! # Containment of split tori by integral conjugacy -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme
open Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.UnitFixedIntegralTorusData

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {H : GroupScheme (Spec (CommRingCat.of k))}
  {M : IntegralModel ↥𝒪[k] k H}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ H} {j : T.toGrp ⟶ H}

/-- In a smooth model with connected special fibre, a closed integral split
torus is carried into one with maximal split special fibre by an integral
conjugator. -/
theorem exists_integral_conjugate_factor (A : UnitFixedIntegralTorusData M i)
    (B : UnitFixedIntegralTorusData M j) (hM : M.IsSmooth)
    [ConnectedSpace M.specialFibre.X.left]
    (hj : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange
      (Spec.algebraMap ↥𝒪[k] 𝓀[k])).obj B.torus)
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] 𝓀[k])).map B.inclusion)) :
    ∃ (g : rationalPoints H) (f : S ⟶ T), g ∈ M.integralPoints ∧
      CommGroupScheme.groupHom f ≫ j ≫ (H.innerIso g).hom = i := by
  let R := ↥𝒪[k]
  let b := Spec.algebraMap R 𝓀[k]
  let c := Spec.algebraMap R k
  let D := (GroupScheme.baseChange b).obj M.group
  let i₀ := (GroupScheme.baseChange b).map A.inclusion
  let j₀ := (GroupScheme.baseChange b).map B.inclusion
  let : HenselianLocalRing R := henselianLocalRing_integer
  let : Smooth M.group.X.hom := hM
  let : Smooth D.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd M.group.X.hom b))
  let : IsAffineHom D.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd M.group.X.hom b))
  let : ConnectedSpace D.X.left := inferInstanceAs (ConnectedSpace M.specialFibre.X.left)
  obtain ⟨U, u, hu, p, hp⟩ := exists_maximalSplitTorus_extension D
    (T := (CommGroupScheme.baseChange b).obj A.torus) i₀
    ⟨A.isSplit.baseChange b, A.closed.baseChange b⟩
  obtain ⟨g₀, e₀, he₀⟩ := smoothMaximalSplitTorusConjugacy 𝓀[k] D
    ((CommGroupScheme.baseChange b).obj B.torus) U j₀ u hj hu
  let f₀ := Additive.ofMul (p ≫ e₀.inv)
  obtain ⟨f, hf⟩ := A.isSplit.hom_fieldBaseChange_surjective b B.isSplit f₀
  have hres : (GroupScheme.baseChange b).map
      (CommGroupScheme.groupHom f ≫ B.inclusion) ≫ (D.innerIso g₀).hom = i₀ := by
    have hf' : (GroupScheme.baseChange b).map (CommGroupScheme.groupHom f) =
        p ≫ e₀.inv := congrArg CommGroupScheme.groupHom hf
    rw [Functor.map_comp, hf', Category.assoc, he₀, Category.assoc, Iso.inv_hom_id_assoc, hp]
  have ht := PointwiseSchemeAction.isTransporter_of_comp_innerIso_eq hres
  let d : Over.mk b ⟶ (Over.map b).obj (Over.mk (𝟙 (Spec (CommRingCat.of 𝓀[k])))) :=
    Over.homMk (𝟙 _) (by simp)
  let g := M.henselianTransporter A.inclusion (CommGroupScheme.groupHom f ≫ B.inclusion)
    A.isSplit hM IsLocalRing.residue_surjective (d ≫ baseChangePointsEquiv b M.group _ g₀)
    ((ht.baseChangePointsEquiv b).restrict d)
  refine ⟨g.genericPoint,
    A.genericIso.inv ≫ (CommGroupScheme.baseChange c).map f ≫ B.genericIso.hom,
    g.genericPoint_mem_integralPoints, ?_⟩
  have hg := g.generic_comm
  change ((GroupScheme.baseChange c).map (CommGroupScheme.groupHom f ≫ B.inclusion) ≫
    M.genericIso.hom) ≫ (H.innerIso g.genericPoint).hom =
    M.genericTorusMap A.torus A.inclusion at hg
  rw [Functor.map_comp, Category.assoc, Category.assoc, A.generic_comm] at hg
  have hB := B.generic_comm
  change (GroupScheme.baseChange c).map B.inclusion ≫ M.genericIso.hom =
    CommGroupScheme.groupHom B.genericIso.hom ≫ j at hB
  have hg' :
      (GroupScheme.baseChange c).map (CommGroupScheme.groupHom f) ≫
        CommGroupScheme.groupHom B.genericIso.hom ≫ j ≫ (H.innerIso g.genericPoint).hom =
        CommGroupScheme.groupHom A.genericIso.hom ≫ i := by
    rw [← Category.assoc _ j, ← hB, Category.assoc]
    exact hg
  change CommGroupScheme.groupHom A.genericIso.inv ≫
    (GroupScheme.baseChange c).map (CommGroupScheme.groupHom f) ≫
      CommGroupScheme.groupHom B.genericIso.hom ≫ j ≫ (H.innerIso g.genericPoint).hom = i
  calc
    _ = CommGroupScheme.groupHom A.genericIso.inv ≫
        CommGroupScheme.groupHom A.genericIso.hom ≫ i :=
      congrArg (CommGroupScheme.groupHom A.genericIso.inv ≫ ·) hg'
    _ = i := by
      rw [← Category.assoc]
      change CommGroupScheme.groupHom (A.genericIso.inv ≫ A.genericIso.hom) ≫ i = i
      rw [Iso.inv_hom_id]
      exact Category.id_comp _

end Langlands.Geometry.Building.UnitFixedIntegralTorusData
