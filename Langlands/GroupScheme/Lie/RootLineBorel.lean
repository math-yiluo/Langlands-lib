import Langlands.GroupScheme.Absolute.DynamicParabolicRecognition
import Langlands.GroupScheme.Rational.GeometricBorelOppositeCocharacter
import Langlands.GroupScheme.Lie.SplitRootExtremal
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Reductive.CharZeroSemisimplicity.TangentStability

/-! # Borel subgroups stabilizing a split root line -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
private theorem coroot_latticePairing_eq (p : SplitPinning G) (b a : p.rootIndex) :
    latticePairing p.torus (p.rootDatum.root b) (p.rootDatum.coroot a) =
      p.rootDatum.pairing b a := by
  change latticePairing p.torus _ _ = p.rootDatum.toLinearMap _ _
  rw [p.isRootDatum.1]

/-- The bracket of a vector of nonnegative coroot weight and a vector of the
root weight remains in the root line. -/
theorem lie_mem_rootLine_of_mem_nonnegativeWeightSpan (p : SplitPinning G)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val) (a : p.rootIndex)
    {x y : Additive (lieKernel G k)}
    (hx : x ∈ nonnegativeWeightSpan p.inclusion (p.rootDatum.coroot a))
    (hy : y ∈ weightSpace p.inclusion (p.rootDatum.root a)) :
    ⁅x, y⁆ ∈ weightSpace p.inclusion (p.rootDatum.root a) := by
  let P := p.rootDatum
  let L := Additive (lieKernel G k)
  let c := P.coroot a
  let E := weightSpace p.inclusion (P.root a)
  let d : L →ₗ[k] L := -(LieAlgebra.ad k L y : Module.End k L)
  let : P.IsReduced := p.isReduced
  have : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
    (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul P.toLinearMap r x)
  have hS : ∀ i j, P.pairing i j = P.pairing j i :=
    rootDatum_pairing_symmetric_of_base P p.base
      (fun i hi j hj => hsym ⟨i, hi⟩ ⟨j, hj⟩)
  suffices h : nonnegativeWeightSpan p.inclusion c ≤ E.comap d by
    have hz : d x ∈ E := h hx
    simpa only [d, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew] using hz
  rw [nonnegativeWeightSpan_def]
  refine iSup₂_le fun β hβ z hz => ?_
  change d z ∈ E
  simp only [d, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew]
  have h := lie_mem_weightSpace_add p.inclusion hz hy
  by_cases hzero : ⁅z, y⁆ = 0
  · exact hzero.symm ▸ E.zero_mem
  have hgrade : 2 ≤ latticePairing p.torus (β + P.root a) c := by
    rw [map_add, LinearMap.add_apply, coroot_latticePairing_eq p a a, P.pairing_same]
    omega
  have hroot : β + P.root a ∈ roots p.inclusion := by
    refine ⟨?_, fun hb => hzero ((Submodule.mem_bot k).mp (hb ▸ h))⟩
    intro he
    rw [he, map_zero, LinearMap.zero_apply] at hgrade
    omega
  obtain ⟨b, hb⟩ := p.isRootDatum.2.1.symm ▸ hroot
  have hb2 : 2 ≤ P.pairing b a := by
    rw [← hb, coroot_latticePairing_eq p b a] at hgrade
    exact hgrade
  have hsmall := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed b a
  have hval (i j : p.rootIndex) : P.pairingIn ℤ i j = P.pairing i j :=
    P.algebraMap_pairingIn ℤ i j
  rw [hval b a, hval a b, ← hS b a] at hsmall
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hsmall
  have hb2' : P.pairing b a = 2 := by omega
  have he := (P.pairing_two_two_iff b a).mp ⟨hb2', (hS a b).trans hb2'⟩
  change _ ∈ weightSpace p.inclusion (P.root a)
  rwa [← hb, he] at h

variable [CharZero k]

/-- A subspace of the ambient Lie algebra stable under brackets with the
image of the subgroup tangent space is adjoint-stable under the subgroup. -/
theorem isStableSubspace_adjoint_restrict_of_lie
    {B : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom B.X.hom]
    [LocallyOfFiniteType B.X.hom] [Smooth B.X.hom] [ConnectedSpace B.X.left]
    (b : B ⟶ G) (W : Submodule k (Additive (lieKernel G k)))
    (hW : ∀ (X : Additive (lieKernel B k)) (y : Additive (lieKernel G k)), y ∈ W →
      ⁅targetMapLinear b k X, y⁆ ∈ W) :
    let c := finiteCoordinates G
    ((adjointRepresentation c).restrict b).IsStableSubspace
      (W.map (c.equiv (CommAlgCat.of (CommRingCat.of k) k)).toLinearMap) := by
  dsimp only
  let c := finiteCoordinates G
  let e := c.equiv (CommAlgCat.of (CommRingCat.of k) k)
  apply MatrixRepresentation.isStableSubspace_of_tangentMatrix
  rintro X _ ⟨y, hy, rfl⟩
  rw [MatrixRepresentation.tangentMatrix_restrict]
  let x := Additive.ofMul (targetMap b k X)
  have hbr : (adjointRepresentation c).tangentMatrix k x.toMul *ᵥ e y = e ⁅x, y⁆ :=
    adjointDifferentialLieHom_apply_bracket c x y
  change (adjointRepresentation c).tangentMatrix k x.toMul *ᵥ e y ∈ _
  rw [hbr]
  exact ⟨_, hW (Additive.ofMul X) y hy, rfl⟩

/-- Each root line of a pinning with symmetric Cartan matrix is preserved by a
geometric Borel through the pinned split maximal torus. -/
theorem exists_geometricBorel_stabilizes_rootLine (p : SplitPinning G)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val) (a : p.rootIndex) :
    ∃ (B : GroupScheme (Spec (CommRingCat.of k))) (b : B ⟶ G) (f : p.torus.toGrp ⟶ B),
      IsGeometricBorelSubgroup b ∧ f ≫ b = p.inclusion ∧
      let c := finiteCoordinates G
      ((adjointRepresentation c).restrict b).IsStableSubspace
        ((weightSpace p.inclusion (p.rootDatum.root a)).map
          (c.equiv (CommAlgCat.of (CommRingCat.of k) k)).toLinearMap) := by
  have := p.isConnectedReductive.smooth
  have := p.isConnectedReductive.connectedSpace
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let ν := p.rootDatum.coroot a
  let eta := regularRefinement p.isSplitTorus p.inclusion ν
  let χ := CommGroupScheme.groupHom eta ≫ p.inclusion
  let B := Dynamic.Affine.parabolicScheme χ
  let b := Dynamic.Affine.parabolicHom χ
  have hb : IsClosedSubgroup b := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  have hrep : (Dynamic.parabolic χ).IsRepresentedBy b :=
    Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hB := isGeometricBorel_of_regular_of_isSplitTorus p.isConnectedReductive p.isSplitTorus
    p.isMaximalTorus eta (regularRefinement_isRegular p.isSplitTorus p.inclusion ν) hb hrep
  let := hb.isAffineHom
  let := hb.locallyOfFiniteType
  let := hB.1.connectedSpace
  let := hB.1.smooth
  have ht := (range_le_centralizer_groupHom_comp p.inclusion eta).trans
    (Dynamic.centralizer_le_parabolic χ)
  refine ⟨B, b, hrep.liftOfLE p.inclusion ht, hB, hrep.liftOfLE_comp p.inclusion ht, ?_⟩
  apply isStableSubspace_adjoint_restrict_of_lie
  intro X y hy
  apply lie_mem_rootLine_of_mem_nonnegativeWeightSpan p hsym a _ hy
  have hX : (targetMap b k X.toMul).val ∈ (Dynamic.parabolic χ).carrier _ := by
    rw [← hrep.2]
    exact SubgroupFunctor.mem_range.mpr ⟨X.toMul.val, rfl⟩
  have hX' := parabolic_regularRefinement_le p.isSplitTorus p.inclusion ν _ hX
  have h := (dynamicLie k G _ (targetMap b k X.toMul)).2.1.mp hX'
  rwa [iSup_nat_weightSpace_cocharacter_eq_nonnegativeWeightSpan p.isSplitTorus] at h

/-- The adjoint representation of a geometric Borel through the split maximal
torus preserves the chosen root line. -/
def RootLineBorelStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G),
    (∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val) → ∀ a : p.rootIndex,
    ∃ (B : GroupScheme (Spec (CommRingCat.of k))) (b : B ⟶ G) (f : p.torus.toGrp ⟶ B),
      IsGeometricBorelSubgroup b ∧ f ≫ b = p.inclusion ∧
      let c := finiteCoordinates G
      ((adjointRepresentation c).restrict b).IsStableSubspace
        ((weightSpace p.inclusion (p.rootDatum.root a)).map
          (c.equiv (CommAlgCat.of (CommRingCat.of k) k)).toLinearMap)

theorem rootLineBorel : RootLineBorelStatement.{u} := by
  intro k _ _ G _ _ p hsym a
  exact exists_geometricBorel_stabilizes_rootLine p hsym a

end Langlands.GroupScheme.Lie
