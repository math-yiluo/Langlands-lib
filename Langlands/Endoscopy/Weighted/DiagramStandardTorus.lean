import Langlands.Endoscopy.Weighted.DiagramStandardLevi
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.Reductive.TitsIndexIndependenceProof
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Torus.CharacterPullbackAnnihilator
import Langlands.GroupScheme.Torus.PointsTensor
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # Restricting a standard Levi embedding to its pinned torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TorusPointsTensor
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem torus_hom_ext {T : CommGroupScheme (Spec (CommRingCat.of K))}
    {G : GroupScheme (Spec (CommRingCat.of K))} (hT : IsSplitTorus T.toGrp)
    {f g : T.toGrp ⟶ G} (h : ∀ y : cocharacterLattice T,
      CommGroupScheme.groupHom y ≫ f = CommGroupScheme.groupHom y ≫ g) : f = g := by
  apply GroupScheme.hom_ext_points
  intro U x
  obtain ⟨z, hz⟩ := (tensorEvaluation_bijective K T hT U).surjective (Additive.ofMul x)
  rw [← show (tensorEvaluation T U z).toMul = x from congrArg Additive.toMul hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul t y =>
    change (t.toMul ≫ (CommGroupScheme.groupHom y).hom.hom) ≫ f.hom.hom =
      (t.toMul ≫ (CommGroupScheme.groupHom y).hom.hom) ≫ g.hom.hom
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun j => t.toMul ≫ j.hom.hom) (h y)
  | add a b ha hb =>
    rw [map_add]
    change ((tensorEvaluation T U a).toMul * (tensorEvaluation T U b).toMul) ≫ f.hom.hom =
      ((tensorEvaluation T U a).toMul * (tensorEvaluation T U b).toMul) ≫ g.hom.hom
    rw [MonObj.mul_comp, MonObj.mul_comp, ha, hb]

theorem DiagramPinned.closed_torus (P : DiagramPinned F K) : IsClosedSubgroup P.pin.inclusion := by
  have : IsAffine P.pin.torus.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _
    ⟨K, inferInstance, inferInstance, P.pin.isSplitTorus⟩
  have : IsAffine P.group.X.left := isAffine_of_isAffineHom P.group.X.hom
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  exact IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) P.pin.isMaximalTorus.2.1

namespace DiagramStandardFace

variable {P M : DiagramPinned F K} {ν : P.datum.Y} (D : DiagramStandardFace P M ν)

/-- Containment of the torus follows from the cocharacter diagram by faithfully flat descent. -/
theorem torus_range : SubgroupFunctor.range (M.pin.inclusion ≫ D.incl) ≤
    SubgroupFunctor.range P.pin.inclusion := by
  let b := algebraBaseMap F K
  have : Flat b := (fieldExtension_fpqc F K).2.1
  have : Surjective b := (fieldExtension_fpqc F K).1
  have : QuasiCompact b := (fieldExtension_fpqc F K).2.2
  have : Mono P.pin.inclusion.hom.hom := P.closed_torus.mono_overHom
  apply SubgroupFunctor.le_range_of_baseChange_le b P.pin.inclusion
  rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, Functor.map_comp]
  obtain ⟨f, hf⟩ := M.pin.isSplitTorus.exists_hom_of_cocharacterMap D.push.toLinearMap
  apply SubgroupFunctor.range_le_of_factor (CommGroupScheme.groupHom f)
  apply torus_hom_ext M.pin.isSplitTorus
  intro y
  refine Eq.trans ?_ (D.torus y).symm
  refine (Category.assoc (CommGroupScheme.groupHom y) (CommGroupScheme.groupHom f)
    P.pin.toSplitPinning.inclusion).symm.trans ?_
  exact congrArg (fun t => CommGroupScheme.groupHom t ≫ P.pin.toSplitPinning.inclusion) (hf y)

/-- The morphism over the ground field obtained by restricting the Levi inclusion. -/
def torusHom : M.pin.torus ⟶ P.pin.torus := by
  have : Mono P.pin.inclusion.hom.hom := P.closed_torus.mono_overHom
  have : Mono M.pin.inclusion.hom.hom := M.closed_torus.mono_overHom
  have : Mono D.incl.hom.hom := D.centralizer.1
  have : Mono (M.pin.inclusion ≫ D.incl).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  exact Additive.ofMul (SubgroupFunctor.factorOfRangeLE D.torus_range)

theorem torusHom_comp : CommGroupScheme.groupHom D.torusHom ≫ P.pin.inclusion =
    M.pin.inclusion ≫ D.incl := by
  have : Mono P.pin.inclusion.hom.hom := P.closed_torus.mono_overHom
  have : Mono M.pin.inclusion.hom.hom := M.closed_torus.mono_overHom
  have : Mono D.incl.hom.hom := D.centralizer.1
  have : Mono (M.pin.inclusion ≫ D.incl).hom.hom := by
    rw [Grp.comp_hom_hom]
    infer_instance
  exact SubgroupFunctor.factorOfRangeLE_comp D.torus_range

theorem torusHom_push (y : M.datum.Y) :
    y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map D.torusHom = D.push y := by
  have : IsClosedImmersion P.pin.toSplitPinning.inclusion.hom.hom.left :=
    P.pin.isMaximalTorus.2.1
  apply TitsIndexIndependence.groupHom_cancel_mono P.pin.toSplitPinning.inclusion
  have e := congrArg ((GroupScheme.baseChange (algebraBaseMap F K)).map) D.torusHom_comp
  rw [Functor.map_comp, Functor.map_comp] at e
  refine Eq.trans ?_ (D.torus y)
  rw [← Category.assoc]
  exact (Category.assoc _ _ _).trans (congrArg (fun f => CommGroupScheme.groupHom y ≫ f) e)

theorem torusHom_pull (χ : P.datum.X) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map D.torusHom ≫ χ = D.pull χ := by
  apply (LinearMap.IsPerfPair.bijective_left M.datum.datum.toLinearMap).injective
  apply LinearMap.ext
  intro y
  rw [D.pairing, ← D.torusHom_push y]
  change M.pin.rootDatum.toLinearMap _ _ = P.pin.rootDatum.toLinearMap _ _
  rw [M.pin.isRootDatum.1, P.pin.isRootDatum.1]
  exact characterLattice.pairing_precompose _ _ _

end DiagramStandardFace
end Langlands.Endoscopy.Weighted
