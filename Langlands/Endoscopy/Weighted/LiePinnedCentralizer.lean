import Langlands.Endoscopy.Weighted.LiePinnedFace
import Langlands.Endoscopy.Weighted.DiagramLieTorusLift
import Langlands.GroupScheme.Dynamic.CommonTorusIntersectionDeterminants
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality

/-! # Comparing the lifted action with the ambient Lie action on a Levi centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LiePinnedLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard ConnectedCentreDatum GeometricLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {M N : DiagramPinned F K} (V : LiePinnedLevi M N)

/-- A group map into the ambient group, inducing the given torus map and
    landing in the centralizer cut out by a cocharacter on the selected face. -/
structure Realization where
  f : M.group ⟶ N.group
  ν : N.datum.Y
  face : V.IsFace ν
  restrict : M.pin.toSplitPinning.inclusion ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map f =
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map V.torus) ≫
      N.pin.toSplitPinning.inclusion
  image : SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map f) ≤
    Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ N.pin.toSplitPinning.inclusion)

local instance pinAffine (P : DiagramPinned F K) :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj P.group).X.hom :=
  P.pin.isConnectedReductive.isAffineHom

local instance pinFinite (P : DiagramPinned F K) :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj P.group).X.hom := by
  have := P.pin.isConnectedReductive.smooth
  infer_instance

variable {V} [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H₀ : LocalFieldIntegralModel F N.group} {g : N.integralPoints H₀} (p : V.Lift g)

/-- The image of the lifted point in the ambient torus. -/
def Lift.image : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K :=
  p.s ≫ (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
    V.torus)).hom.hom

theorem Lift.characterValue_image (α : Q M.datum) :
    Lie.characterValue (V.inclusion α) p.image = Lie.characterValue (V.inclusion α) p.t := by
  refine (Lie.characterValue_comp ((CommGroupScheme.baseChange (algebraBaseMap F K)).map V.torus)
    (V.inclusion α) p.s).symm.trans ?_
  exact (congrArg (fun χ => Lie.characterValue χ p.s) (V.restrict_inclusion α)).trans (p.hs α)

private theorem adjoint_eq_on_centralizer {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (hT : IsSplitTorus T.toGrp)
    (j : T.toGrp ⟶ G) (ν : cocharacterLattice T) (s t : Lie.AffinePoints T.toGrp K)
    (hc : ∀ χ : characterLattice T, latticePairing T χ ν = 0 → weightSpace j χ ≠ ⊥ →
      Lie.characterValue χ s = Lie.characterValue χ t)
    {Y : Additive (lieKernel G K)} (hY : Y ∈ RelativeRoot.tangentSubmodule
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ j))) :
    GroupScheme.adjoint G K (s ≫ j.hom.hom) Y = GroupScheme.adjoint G K (t ≫ j.hom.hom) Y := by
  let A := GroupScheme.adjoint G K (s ≫ j.hom.hom)
  let B := GroupScheme.adjoint G K (t ≫ j.hom.hom)
  suffices RelativeRoot.tangentSubmodule (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ j)) ≤
      LinearMap.ker (A - B) from sub_eq_zero.mp (LinearMap.mem_ker.mp (this hY))
  rw [tangentSubmodule_centralizer_eq_weightRegion hT j ν]
  refine iSup_le fun χ => iSup_le fun hz => ?_
  by_cases hw : weightSpace j χ = ⊥
  · exact le_trans hw.le bot_le
  intro X hX
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  have hid : lieKernelMapLinear G (Algebra.ofId (CommRingCat.of K) K) X = X := by
    have he : Algebra.ofId (CommRingCat.of K) K = AlgHom.id (CommRingCat.of K) K :=
      AlgHom.ext fun _ => rfl
    rw [he]
    exact Lie.kernelCoefficientMap_id G X
  have hi := hX K s
  have ht := hX K t
  rw [hid, hc χ hz hw] at hi
  rw [hid] at ht
  exact hi.trans ht.symm

/-- The ambient adjoint actions agree on the entire Lie algebra of the centralizer. -/
theorem Lift.adjoint_eq {ν : N.datum.Y} (hν : V.IsFace ν)
    {Y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj N.group) K)}
    (hY : Y ∈ RelativeRoot.tangentSubmodule
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ N.pin.toSplitPinning.inclusion))) :
    GroupScheme.adjoint ((GroupScheme.baseChange (algebraBaseMap F K)).obj N.group) K
        (p.image ≫ N.pin.toSplitPinning.inclusion.hom.hom) Y =
      GroupScheme.adjoint ((GroupScheme.baseChange (algebraBaseMap F K)).obj N.group) K
        (p.t ≫ N.pin.toSplitPinning.inclusion.hom.hom) Y := by
  refine adjoint_eq_on_centralizer N.pin.toSplitPinning.isSplitTorus
    N.pin.toSplitPinning.inclusion ν p.image p.t ?_ hY
  intro χ hz hw
  obtain ⟨α, rfl⟩ := hν.weight_mem_range χ hz hw
  exact p.characterValue_image α

variable (R : V.Realization)

theorem Realization.adjoint_target
    (Y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M.group) K)) :
    Lie.targetMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).map R.f) K
      (GroupScheme.adjoint ((GroupScheme.baseChange (algebraBaseMap F K)).obj M.group) K
        (p.s ≫ M.pin.toSplitPinning.inclusion.hom.hom) Y) =
    GroupScheme.adjoint ((GroupScheme.baseChange (algebraBaseMap F K)).obj N.group) K
        (p.t ≫ N.pin.toSplitPinning.inclusion.hom.hom)
      (Lie.targetMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).map R.f) K Y) := by
  let f := (GroupScheme.baseChange (algebraBaseMap F K)).map R.f
  have hY : Lie.targetMapLinear f K Y ∈ RelativeRoot.tangentSubmodule
      (Dynamic.centralizer (CommGroupScheme.groupHom R.ν ≫ N.pin.toSplitPinning.inclusion)) :=
    RelativeRoot.tangentSubmodule_mono R.image (show Lie.targetMapLinear f K Y ∈
      RelativeRoot.tangentSubmodule (SubgroupFunctor.range f) from ⟨Y.toMul.val, rfl⟩)
  refine (adjoint_comp_targetMapLinear f (p.s ≫ M.pin.toSplitPinning.inclusion.hom.hom) Y).symm.trans ?_
  have e : (p.s ≫ M.pin.toSplitPinning.inclusion.hom.hom) ≫ f.hom.hom =
      p.image ≫ N.pin.toSplitPinning.inclusion.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, show M.pin.toSplitPinning.inclusion ≫ f = _ from R.restrict]
    exact (Category.assoc _ _ _).symm
  rw [e]
  exact p.adjoint_eq R.face hY

/-- On geometric Lie vectors the differential of the specified group map
    intertwines conjugation by the lift and by the ambient torus point. -/
theorem Realization.map_action (Y : Additive (lieKernel M.group K)) :
    Lie.targetMapLinear R.f K (M.includePoint p.s • Y) =
      N.includePoint p.t • Lie.targetMapLinear R.f K Y := by
  obtain ⟨X, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv F K M.group K).surjective Y
  have h := congrArg (Lie.kernelBaseChangeLinearEquiv F K N.group K) (R.adjoint_target p X)
  rw [Lie.kernelBaseChangeLinearEquiv_target, Lie.kernelBaseChangeLinearEquiv_adjoint,
    Lie.kernelBaseChangeLinearEquiv_adjoint, Lie.kernelBaseChangeLinearEquiv_target] at h
  exact h

end Langlands.Endoscopy.Weighted.LiePinnedLevi
