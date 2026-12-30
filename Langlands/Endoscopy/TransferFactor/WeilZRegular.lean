import Langlands.Endoscopy.TransferFactor.WeilZExtension
import Langlands.GroupScheme.SubgroupPreimageQuotient
import Langlands.GroupScheme.Torus.CentralExtensionProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.SimplyConnected.CoverPreimageToolkit
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.GaloisPointDescent

/-! # Strong regularity and conjugate lifts through central torus quotients -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.ZTransferData

universe u
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G Q : GroupScheme (Spec (CommRingCat.of F))}
  {Z T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : Z.toGrp ⟶ G} {p : G ⟶ Q}

open SubgroupPreimage in
/-- The preimage of a maximal torus is a maximal torus. -/
theorem preimage_maximal (h : IsZExtension i p) {j : T.toGrp ⟶ Q} (hj : IsMaximalTorus j) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ G),
      IsMaximalTorus a ∧ SubgroupFunctor.range a = (SubgroupFunctor.range j).comap p := by
  let := h.closed.mono_overHom
  let := hj.2.1.mono_overHom
  let := h.source_reductive.isAffineHom
  let := h.target_reductive.isAffineHom
  have : IsAffineHom (p.hom.hom.left ≫ Q.X.hom) := by rw [Over.w]; infer_instance
  have hp : IsAffineHom p.hom.hom.left := IsAffineHom.of_comp _ Q.X.hom
  have hA : IsTorus (groupScheme p j) :=
    centralTorusExtensionStatement F _ Z (quotientKernelInclusion p j i h.quotient)
      h.induced.isTorus (isClosedSubgroup_quotientKernelInclusion p j i h.quotient h.closed hj.2.1)
      (isCentral_quotientKernelInclusion p j i h.quotient h.central) T (projection p j) hj.1
      (MorphismProperty.of_isPullback (isPullback_scheme p j) hp)
      (isFppfQuotient_projection_of_kernel p j i h.quotient)
  let A : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { groupScheme p j with comm := hA.isCommMonObj }
  let a : A.toGrp ⟶ G := inclusion p j
  let t : A.toGrp ⟶ T.toGrp := projection p j
  have ht := isFppfQuotient_projection_of_kernel p j i h.quotient
  let : Flat t.hom.hom.left := ht.1
  let : Surjective t.hom.hom.left := ht.2.1
  let : IsAffineHom t.hom.hom.left := MorphismProperty.of_isPullback (isPullback_scheme p j) hp
  have hs : a ≫ p = t ≫ j := subgroupIntersection_condition p j
  refine ⟨A, a, isMaximalTorus_of_torusCentralizer_eq (T := A) hA
    (SubgroupPreimage.isClosedSubgroup p j hj.2.1) ?_, range_inclusion p j⟩
  have hmap : torusCentralizer (T := A) a ≤
      (torusCentralizer (T := A) (a ≫ p)).comap p := by
    intro U x hx V b y
    have hc := (hx V b y).map ((yonedaGrp.map p).app (Opposite.op V)).hom
    change Commute ((b ≫ x) ≫ p.hom.hom) ((y ≫ a.hom.hom) ≫ p.hom.hom) at hc
    change Commute (b ≫ x ≫ p.hom.hom) (y ≫ (a ≫ p).hom.hom)
    simpa only [Grp.comp_hom_hom, Category.assoc] using hc
  apply le_antisymm _ (range_le_torusCentralizer (T := A) a)
  rw [hs, torusCentralizer_comp_of_fpqc (T₁ := A) (T₂ := T) t j,
    maximalTorusCentralizer F Q h.target_reductive T j hj] at hmap
  exact hmap.trans_eq (range_inclusion p j).symm

private theorem map_extend (x : affinePoints G (CommAlgCat.of F F)) :
    affinePointsTarget G p (CommAlgCat.of F K) (GaloisPoint.extend F K G x) =
      GaloisPoint.extend F K Q (affinePointsTarget G p (CommAlgCat.of F F) x) := by
  simp only [affinePointsTarget_apply, GaloisPoint.extend, affinePointMap_apply, Category.assoc]

variable [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom]

/-- A strongly regular point stays strongly regular at every rational lift.
Its geometric centralizer is exactly the preimage of the original centralizer. -/
theorem regular_lift (h : IsZExtension i p)
    {x : affinePoints G (CommAlgCat.of F F)} {g : affinePoints Q (CommAlgCat.of F F)}
    (hx : affinePointsTarget G p (CommAlgCat.of F F) x = g) (hg : IsStronglyRegularPoint F K g) :
    IsStronglyRegularPoint F K x ∧
      ∀ y : affinePoints G (CommAlgCat.of F K),
        Commute (affinePointsTarget G p (CommAlgCat.of F K) y) (GaloisPoint.extend F K Q g) →
          Commute y (GaloisPoint.extend F K G x) := by
  obtain ⟨T, j, hj, hcent⟩ := hg
  obtain ⟨A, a, ha, he⟩ := preimage_maximal h hj
  let r := affinePointsTarget G p (CommAlgCat.of F K)
  have hp : r (GaloisPoint.extend F K G x) = GaloisPoint.extend F K Q g := by
    rw [← hx, ← map_extend]
  have mem (y : affinePoints G (CommAlgCat.of F K)) :
      y ∈ (affinePointsTarget A.toGrp a (CommAlgCat.of F K)).range ↔
        Commute (r y) (GaloisPoint.extend F K Q g) := by
    rw [show Commute (r y) (GaloisPoint.extend F K Q g) ↔ _ from hcent (r y)]
    change y ∈ (SubgroupFunctor.range a).carrier _ ↔ _
    rw [he]
    rfl
  have backward (y : affinePoints G (CommAlgCat.of F K))
      (hy : y ∈ (affinePointsTarget A.toGrp a (CommAlgCat.of F K)).range) :
      Commute y (GaloisPoint.extend F K G x) := by
    obtain ⟨v, hv⟩ := hy
    obtain ⟨w, hw⟩ := (mem (GaloisPoint.extend F K G x)).mpr (by rw [hp])
    rw [← hv, ← hw]
    exact (Commute.all v w).map _
  refine ⟨⟨A, a, ha, fun y => ⟨fun hy => (mem y).mpr ?_, backward y⟩⟩,
    fun y hy => backward y ((mem y).mpr hy)⟩
  rw [← hp]
  exact (show Commute y (GaloisPoint.extend F K G x) from hy).map r

/-- Geometrically conjugate rational lifts over the same strongly regular point agree. -/
theorem eq_of_conj (h : IsZExtension i p)
    {x x' : affinePoints G (CommAlgCat.of F F)} {g : affinePoints Q (CommAlgCat.of F F)}
    (hx : affinePointsTarget G p (CommAlgCat.of F F) x = g)
    (hx' : affinePointsTarget G p (CommAlgCat.of F F) x' = g)
    (hg : IsStronglyRegularPoint F K g) (y : affinePoints G (CommAlgCat.of F K))
    (hy : y * GaloisPoint.extend F K G x * y⁻¹ = GaloisPoint.extend F K G x') : x = x' := by
  have hm := congrArg (affinePointsTarget G p (CommAlgCat.of F K)) hy
  rw [map_mul, map_mul, map_inv, map_extend, map_extend, hx, hx'] at hm
  have hc := (regular_lift h hx hg).2 y (mul_inv_eq_iff_eq_mul.mp hm)
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply GaloisPoint.extend_injective F K G
  rw [← hy, hc.eq, mul_inv_cancel_right]

end Langlands.Endoscopy.TransferFactor.Weil.ZTransferData
