import Langlands.Ngo.Hitchin.UnframedPicardModel
import Langlands.GroupScheme.Dynamic.Uniqueness
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality

/-! # Bounding global sections via the comparison on a dense open -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

namespace Langlands.Ngo.Hitchin

private theorem injective_on_open {X : Scheme.{u}} {J K : CommGroupScheme X}
    (j : J ⟶ K) (V : X.Opens) [IsIso ((CommGroupScheme.baseChange V.ι).map j)]
    {T : Over V.toScheme} (a b : (Over.map V.ι).obj T ⟶ J.X)
    (h : a ≫ (CommGroupScheme.groupHom j).hom.hom = b ≫ (CommGroupScheme.groupHom j).hom.hom) :
    a = b := by
  let d := (CommGroupScheme.baseChange V.ι).map j
  have : IsIso (CommGroupScheme.groupHom d).hom.hom := by
    refine ⟨(CommGroupScheme.groupHom (inv d)).hom.hom, ?_, ?_⟩
    · exact congrArg (fun i => (CommGroupScheme.groupHom i).hom.hom) (IsIso.hom_inv_id d)
    · exact congrArg (fun i => (CommGroupScheme.groupHom i).hom.hom) (IsIso.inv_hom_id d)
  let e := baseChangePointsEquiv V.ι J.toGrp T
  let g := baseChangePointsEquiv V.ι K.toGrp T
  have he (z : (Over.map V.ι).obj T ⟶ J.X) :
      g (e.symm z ≫ (CommGroupScheme.groupHom d).hom.hom) =
        z ≫ (CommGroupScheme.groupHom j).hom.hom := by
    apply Over.OverMorphism.ext
    have hz : (e.symm z).left ≫ pullback.fst J.X.hom V.ι = z.left :=
      congrArg Over.Hom.left (e.apply_symm_apply z)
    rw [Over.comp_left, ← hz, Category.assoc]
    change ((e.symm z).left ≫ (CommGroupScheme.groupHom d).hom.hom.left) ≫
      pullback.fst K.X.hom V.ι = _
    rw [Category.assoc]
    exact congrArg ((e.symm z).left ≫ ·) (pullback.lift_fst _ _ _)
  exact e.symm.injective ((cancel_mono (CommGroupScheme.groupHom d).hom.hom).mp
    (g.injective ((he a).trans (h.trans (he b).symm))))

/-- A schematically dense open remains schematically dense after flat pullback.
In particular equality of the images of two sections detects their equality
over arbitrary test schemes over the ground field. -/
theorem injective_on_sections {X : Scheme.{u}} {J K : CommGroupScheme X}
    [IsSeparated J.X.hom] (j : J ⟶ K) (V : X.Opens) [QuasiCompact V.ι]
    [IsSchemeTheoreticallyDominant V.ι] [IsIso ((CommGroupScheme.baseChange V.ι).map j)]
    (T : Over X) [Flat T.hom] :
    Function.Injective (fun a : T ⟶ J.X => a ≫ (CommGroupScheme.groupHom j).hom.hom) := by
  intro a b h
  apply Over.OverMorphism.ext
  refine Langlands.GroupScheme.ext_of_isSchemeTheoreticallyDominant J.X.hom ((Over.w a).trans (Over.w b).symm)
    (pullback.snd V.ι T.hom) ?_
  let W := Over.mk (pullback.fst V.ι T.hom)
  let u : (Over.map V.ι).obj W ⟶ T := Over.homMk (pullback.snd V.ι T.hom) pullback.condition.symm
  have hu : u ≫ a = u ≫ b := injective_on_open j V _ _ (by
    rw [Category.assoc, Category.assoc]
    exact congrArg (u ≫ ·) h)
  exact congrArg Over.Hom.left hu

theorem unframedPicardOfComparison : UnframedPicardOfComparisonStatement.{u} := by
  intro k _ _ Y _ _ _ J _ _ K j V hV hj hK
  have hY : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom
  have : GeometricallyIntegral Y.hom :=
    geometricallyIntegral_of_smooth_geometricallyConnected _
  have : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsDominant V.ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact V.isOpen.dense hV
  have : IsSchemeTheoreticallyDominant V.ι := .of_isDominant _
  obtain ⟨F,e,hF,het,hn⟩ := hK
  let a := (CommGroupScheme.groupHom j).hom.hom
  let m (T : Over (Spec (.of k))) : (family Y T ⟶ J.X) →* (family Y T ⟶ K.X) :=
    { toFun := (· ≫ a)
      map_one' := MonObj.one_comp a
      map_mul' := fun x y => MonObj.mul_comp x y a }
  have he : SectionsEmbedInFiniteEtale Y J := by
    refine ⟨F,fun T => (e T).toMonoidHom.comp (m T),hF,het,?_,?_⟩
    · intro T
      have : Flat (family Y T).hom := inferInstanceAs (Flat (pullback.snd T.hom Y.hom))
      exact (e T).injective.comp (injective_on_sections j V (family Y T))
    · intro S T f x
      change e S (((Over.pullback Y.hom).map f ≫ x) ≫ a) = f ≫ e T (x ≫ a)
      rw [Category.assoc, hn]
  exact ⟨he,fun prem => prem Y J he⟩

end Langlands.Ngo.Hitchin
