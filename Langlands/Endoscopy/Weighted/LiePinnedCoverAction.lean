import Langlands.Endoscopy.Weighted.DiagramLieCoverIntegral
import Langlands.Endoscopy.Weighted.LiePinnedDifferential

/-! # The lifted torus action on the centralizer for a covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LiePinnedCoverLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard ConnectedCentreDatum
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {M N : DiagramPinned F K} (V : LiePinnedCoverLevi M N)

/-- Every ambient root on the face is the image of an integral combination of
    the simple roots of the source. -/
theorem IsFace.mem_range {V : LiePinnedCoverLevi M N} {ν : N.datum.Y} (hν : V.IsFace ν)
    (i : N.datum.I) (hi : N.datum.datum.root' i ν = 0) :
    N.datum.datum.root i ∈ LinearMap.range V.inclusion := by
  let f := N.datum.datum.toLinearMap.flip ν
  have aux (x : N.datum.X)
      (hx : x ∈ AddSubmonoid.closure (N.datum.datum.root '' N.datum.base.support)) :
      0 ≤ f x ∧ (f x = 0 → x ∈ LinearMap.range V.inclusion) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨(hν ⟨j, hj⟩).1, fun h => ?_⟩
      obtain ⟨k, hk⟩ := (hν ⟨j, hj⟩).2.mp h
      exact ⟨M.datum.base.toWeightBasisInt k, (V.inclusion_simple k).trans
        (congrArg N.datum.datum.root (congrArg Subtype.val hk))⟩
    | zero =>
      rw [map_zero]
      exact ⟨le_rfl, fun _ => Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      refine ⟨add_nonneg hx.1 hy.1, fun h => ?_⟩
      obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).mp h
      exact Submodule.add_mem _ (hx.2 hx0) (hy.2 hy0)
  change f (N.datum.datum.root i) = 0 at hi
  rcases N.datum.base.root_mem_or_neg_mem i with hp | hn
  · exact (aux _ hp).2 hi
  · exact (LinearMap.range V.inclusion).neg_mem_iff.mp
      ((aux _ hn).2 (by rw [map_neg, hi, neg_zero]))

theorem IsFace.weight_mem_range {V : LiePinnedCoverLevi M N} {ν : N.datum.Y} (hν : V.IsFace ν)
    (χ : characterLattice N.pin.toSplitPinning.torus)
    (hz : latticePairing N.pin.toSplitPinning.torus χ ν = 0)
    (hw : weightSpace N.pin.toSplitPinning.inclusion χ ≠ ⊥) :
    χ ∈ LinearMap.range V.inclusion := by
  by_cases hχ : χ = 0
  · subst χ
    exact Submodule.zero_mem _
  have hr : χ ∈ roots N.pin.toSplitPinning.inclusion := ⟨hχ, hw⟩
  rw [← N.pin.toSplitPinning.isRootDatum.2.1] at hr
  obtain ⟨i, rfl⟩ := hr
  rw [← N.pin.toSplitPinning.isRootDatum.1] at hz
  exact hν.mem_range i hz

/-- The prescribed torus map pulls the entire included root lattice back identically. -/
theorem restrict_inclusion (α : Q M.datum) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map V.torus ≫ V.inclusion α = α.val := by
  let j := (CommGroupScheme.baseChange (algebraBaseMap F K)).map V.torus
  let f : N.datum.X →+ M.datum.X := Preadditive.leftComp (Gm _) j
  have e : f.toIntLinearMap.comp V.inclusion = (Q M.datum).subtype := by
    apply M.datum.base.toWeightBasisInt.ext
    intro i
    rw [LinearMap.comp_apply, V.inclusion_simple, Submodule.subtype_apply,
      M.datum.base.coe_toWeightBasisInt_apply]
    exact V.restrict i
  exact LinearMap.congr_fun e α

end Langlands.Endoscopy.Weighted.LiePinnedCoverLevi

namespace Langlands.Endoscopy.Weighted.LiePinnedCoverLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard ConnectedCentreDatum GeometricLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {M N : DiagramPinned F K} (V : LiePinnedCoverLevi M N)

attribute [local instance] LiePinnedLevi.pinAffine LiePinnedLevi.pinFinite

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

end Langlands.Endoscopy.Weighted.LiePinnedCoverLevi
