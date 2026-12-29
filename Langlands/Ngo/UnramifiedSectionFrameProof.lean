import Langlands.Ngo.UnramifiedSectionFrame
import Langlands.Ngo.CameralFibrePoints

/-! # Restriction of sections through the specified torus comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open LocalGalois.Separable ToralTwist Nonstandard
universe u i y
attribute [local instance] PinnedOrbit.affine

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (.of F))}

local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private theorem extend_projection (N : IntegralModel ↥𝒪[F] F G)
    (x : rationalPoints N.baseChangeUnramified.group) :
    let v := baseChangeCoeffEquiv F (inertiaFixedField F) G (N.baseChangeUnramified.integralPointMap x)
    let w := GaloisPoint.relativeExtend F (inertiaFixedField F) (SeparableClosure F) G v
    w.left ≫ N.genericIso.inv.hom.hom.left ≫ pullback.fst N.group.X.hom (Spec.algebraMap ↥𝒪[F] F) =
      (unramifiedGenericPoint F).left ≫ x.left ≫ pullback.fst N.group.X.hom (unramifiedDisc F).left := by
  intro v w
  let R := fixedFieldIntegers F
  let U := inertiaFixedField F
  let j := Spec.algebraMap U (SeparableClosure F)
  have hw : w.left = j ≫ v.left := rfl
  rw [hw, Category.assoc]
  change j ≫ (baseChangeCoeffEquiv F U G (N.baseChangeUnramified.integralPointMap x)).left ≫ _ =
    (j ≫ Spec.algebraMap R U) ≫ _
  rw [baseChangeCoeffEquiv_left, N.baseChangeUnramified.integralPointMap_left]
  simp only [Category.assoc]
  have h := N.baseChangeGenericIso_hom_fst R U
  change N.baseChangeUnramified.genericIso.hom.hom.hom.left ≫ pullback.fst G.X.hom (baseMap F U) ≫
    N.genericIso.inv.hom.hom.left ≫ pullback.fst N.group.X.hom (Spec.algebraMap ↥𝒪[F] F) =
    pullback.fst N.baseChangeUnramified.group.X.hom (Spec.algebraMap R U) ≫
      pullback.fst N.group.X.hom (unramifiedDisc F).left at h
  rw [h, pullback.lift_fst_assoc, Category.assoc]

end

theorem unramifiedSectionFrame : UnramifiedSectionFrameStatement.{u,i,y} := by
  intro F _ _ _ _ D k _ _ ρ A W c J s P K a ha hf hs N b d z x v w T y
  let e := Descent.pullbackComparison a.left (Spec.algebraMap ↥𝒪[F] F) c.left ha.symm
    K.pair.centralizer
  let l := K.unramifiedSectionIso a ha hf hs
  have h := extend_projection N (rationalPoints.map l.inv z)
  have h' := congrArg (· ≫ pullback.fst K.pair.centralizer.X.hom a.left) h
  change (w.left ≫ (K.torus.inv.hom.hom.left ≫ e.inv.hom.hom.left) ≫
      pullback.fst ((baseChange a.left).obj K.pair.centralizer).X.hom (Spec.algebraMap ↥𝒪[F] F)) ≫
        pullback.fst K.pair.centralizer.X.hom a.left =
    (d.left ≫ (z.left ≫ l.inv.hom.hom.left) ≫
      pullback.fst ((baseChange a.left).obj K.pair.centralizer).X.hom (unramifiedDisc F).left) ≫
        pullback.fst K.pair.centralizer.X.hom a.left at h'
  simp only [Category.assoc, e, l, KostantOrbit.unramifiedSectionIso,
    Descent.pullbackComparison_inv_fst] at h'
  have hy : y.left = d.left ≫ x.left := by
    change (baseChangePointsEquiv c.left K.pair.centralizer T (w ≫ K.torus.inv.hom.hom)).left =
      d.left ≫ (baseChangeBasePointsEquiv b.left K.pair.centralizer z).left
    rw [baseChangePointsEquiv_left, Over.comp_left, Category.assoc, baseChangeBasePointsEquiv_left]
    exact h'
  refine ⟨hy, ?_⟩
  intro t
  let g := K.pair.groupElement (c := b) x
  have hg : K.pair.groupElement (c := parameter c T) y = d ≫ g := by
    apply Over.OverMorphism.ext
    change (Cameral.Fibre.point P.U.adjointAction K.pair.pair.sectionMap (parameter c T) y).left =
      (d ≫ Cameral.Fibre.point P.U.adjointAction K.pair.pair.sectionMap b x).left
    simp only [Cameral.Fibre.point_left, Over.comp_left, hy, Category.assoc]
  rw [hg]
  have hn := P.B.splitGroupFrame_natural d t ((P.B.splitGroupFrame t).symm g)
  have hn' := hn.trans (congrArg (d ≫ ·) ((P.B.splitGroupFrame t).apply_symm_apply g))
  have he := (P.B.splitGroupFrame (ρ.F.map d.op t)).symm_apply_eq.mpr hn'.symm
  exact congrArg (fun f => f.left) he

end Langlands.Ngo
