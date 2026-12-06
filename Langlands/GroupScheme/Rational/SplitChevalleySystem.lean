import Langlands.GroupScheme.Rational.ChevalleySystemSigns
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates
import Langlands.GroupScheme.SplitExistence.SteinbergPoints

/-! # Chevalley systems from a split pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.SplitExistence Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.GroupScheme.SplitPinning

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {D : ChevalleyData p.rootDatum p.base} (M : D.ChevGroup k)

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
private local instance : p.rootDatum.IsReduced := p.isReduced
private local instance : IsAffineHom M.H.X.hom := M.affine

local notation "opp" => negIndex p.rootDatum

private abbrev chevalleyPointMap : rationalPoints M.H →* rationalPoints G :=
  rationalPoints.map (p.chevalleyIso M).groupIso.hom

local notation "F" => p.chevalleyPointMap M

private theorem chevalleyRoot_rationalPoint (α : p.rootIndex) (t : k) :
    (p.chevalleyRootParametrization M α).rationalPoint t = F (M.rootPt α t) :=
  (p.chevalleyRootParametrization_rationalPoint M α t).trans
    (p.chevalleyRootCoordEquiv_apply M α t)

private def modelRootParametrization (α : p.rootIndex) : p.RootParametrization α :=
  (p.chevalleyRootParametrization M α).scale (signUnit (D.steinbergSign α))

local notation "xM" => p.modelRootParametrization M

private theorem modelRoot_rationalPoint (α : p.rootIndex) (t : k) :
    (xM α).rationalPoint t = F (M.steinbergX α t) := by
  rw [modelRootParametrization, RootParametrization.scale_rationalPoint, chevalleyRoot_rationalPoint]
  rfl

private theorem modelRoot_unitPoint (α : p.rootIndex) :
    (xM α).unitPoint = F (M.steinbergX α 1) :=
  p.modelRoot_rationalPoint M α 1

private theorem modelRoot_unitPoint_inv (α : p.rootIndex) :
    (xM α).unitPoint⁻¹ = F (M.steinbergX α (-1)) :=
  ((xM α).rationalPoint_neg 1).symm.trans (p.modelRoot_rationalPoint M α (-1))

private theorem modelRoot_eqOrInv (α : p.rootIndex) :
    EqOrInv (xM α).unitPoint (p.chevalleyRootParametrization M α).unitPoint := by
  change EqOrInv ((xM α).rationalPoint 1) ((p.chevalleyRootParametrization M α).rationalPoint 1)
  rw [modelRootParametrization, RootParametrization.scale_rationalPoint, coe_signUnit, mul_one]
  rcases Int.units_eq_one_or (D.steinbergSign α) with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simpa [h] using (p.chevalleyRootParametrization M α).rationalPoint_neg 1)

private theorem modelRoot_simple (m : p.NormalizedSimpleRootParametrizations) (a : p.base.support) :
    (xM a).unitPoint = (m a).unitPoint := by
  rw [modelRoot_unitPoint, M.steinbergX_simple, ← chevalleyRoot_rationalPoint]
  change _ ≫ (p.chevalleyRootParametrization M a).hom.hom.hom = _ ≫ (m a).hom.hom.hom
  rw [p.chevalleyRootParametrization_eq_normalized M a (m a)]

private theorem chevalleyMap_mem_normalizer {n : rationalPoints M.H}
    (hn : n ∈ normalizerPoints M.t) : F n ∈ normalizerPoints p.inclusion :=
  (mem_normalizerPoints_transport_iff (p.chevalleyIso M).torusIso (p.chevalleyIso M).groupIso
    (p.chevalleyIso_square M) n).mpr hn

private theorem lower_upper_lower_at_one :
    sl2Lower (-1 : k) * sl2Upper 1 * sl2Lower (-1) = sl2Weyl := by
  have hd : sl2Diag (1 : kˣ) = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2Diag]
  simpa only [inv_one, Units.val_one, hd, one_mul] using
    sl2Lower_mul_sl2Upper_mul_sl2Lower (1 : kˣ)

private theorem modelRoot_opposite_product (α : p.rootIndex) :
    (xM (opp α)).unitPoint⁻¹ * (xM α).unitPoint * (xM (opp α)).unitPoint⁻¹ =
      F (M.rootRankOne α sl2Weyl) := by
  have h := congrArg (M.rootRankOne α) (lower_upper_lower_at_one (k := k))
  simp only [map_mul, M.rootRankOne_upper, M.rootRankOne_lower] at h
  rw [p.modelRoot_unitPoint_inv M, p.modelRoot_unitPoint M, ← map_mul, ← map_mul]
  exact congrArg F h

private theorem modelRoot_opposite (α : p.rootIndex) :
    RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root α) (xM α).unitPoint
      ((xM (opp α)).unitPoint⁻¹, (xM (opp α)).unitPoint⁻¹) := by
  have hroot : p.rootDatum.root (opp α) = -p.rootDatum.root α := by
    rw [negIndex_apply, p.rootDatum.root_reflectionPerm, p.rootDatum.reflection_apply_self]
  have hmem := (xM (opp α)).unitPoint_mem
  rw [hroot] at hmem
  refine ⟨Subgroup.inv_mem _ hmem, Subgroup.inv_mem _ hmem, ?_⟩
  change (xM (opp α)).unitPoint⁻¹ * (xM α).unitPoint * (xM (opp α)).unitPoint⁻¹ ∈ _
  rw [modelRoot_opposite_product]
  exact p.chevalleyMap_mem_normalizer M ⟨_, M.isNormalizingPoint_rootRankOne_weyl α⟩

private theorem titsNormalizerPoint_eq_model (a : p.base.support) :
    (p.titsNormalizerPoint a : rationalPoints G) = F (M.weylPoint a) := by
  let m := p.normalizedSimpleRootParametrizations
  have hm := p.modelRoot_simple M m a
  have hp := p.modelRoot_opposite M a
  rw [hm] at hp
  change (m a).toRootParametrization.reflectionRepresentative.point = _
  rw [(m a).toRootParametrization.reflectionRepresentative_point_of_pair hp]
  change (xM (opp a)).unitPoint⁻¹ * (m a).unitPoint * (xM (opp a)).unitPoint⁻¹ = _
  rw [← hm]
  have h := M.rootPt_opp_mul_rootPt_mul_rootPt_opp a (1 : kˣ)
  have hχ : corootCharRing (P := p.rootDatum) a
      (Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toMonoidHom (1 : kˣ)) = 1 := by
    ext χ
    simp [corootCharRing]
  have ht : M.torusPt (1 : Multiplicative (characterLattice p.torus) →* _) = 1 := by
    rw [ChevGroup.torusPt, map_one, MonObj.one_comp]
  simp only [inv_one, Units.val_one, hχ, ht, one_mul] at h
  rw [p.modelRoot_unitPoint_inv M, p.modelRoot_unitPoint M, ← map_mul, ← map_mul,
    M.steinbergX_simple, M.steinbergX_opposite_simple, negIndex_apply, h]

private theorem modelRoot_conj_simple (a : p.base.support) (β : p.rootIndex) :
    EqOrInv (MulAut.conj (p.titsNormalizerPoint a : rationalPoints G) (xM β).unitPoint)
      (xM (p.rootDatum.reflectionPerm a β)).unitPoint := by
  let f := MulAut.conj (p.titsNormalizerPoint a : rationalPoints G)
  refine ((p.modelRoot_eqOrInv M β).map f).trans (EqOrInv.trans ?_
    (p.modelRoot_eqOrInv M (p.rootDatum.reflectionPerm a β)).symm)
  obtain ⟨ε, hε⟩ := M.exists_weylPoint_conj_rootPt a β
  have h := congrArg F (hε 1)
  simp only [map_mul, map_inv, mul_one] at h
  change EqOrInv ((p.titsNormalizerPoint a : rationalPoints G) *
    (p.chevalleyRootParametrization M β).rationalPoint 1 *
    (p.titsNormalizerPoint a : rationalPoints G)⁻¹)
    ((p.chevalleyRootParametrization M _).rationalPoint 1)
  rw [chevalleyRoot_rationalPoint, titsNormalizerPoint_eq_model, h]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl (by simp only [Units.val_one, Int.cast_one, chevalleyRoot_rationalPoint])
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [← chevalleyRoot_rationalPoint, RootParametrization.rationalPoint_neg]
    exact Or.inr rfl

private theorem modelRoot_reflection_mem_titsNormalizer (α : p.rootIndex) :
    (xM α).reflectionRepresentative.normalizerPoint ∈ p.titsNormalizer := by
  obtain ⟨n, hn, a, ha⟩ := p.exists_titsNormalizer_send_simple α
  have h := conj_rootPoints_of_mem_titsNormalizer (p.modelRoot_conj_simple M) hn a
  rw [ha] at h
  have hr := root_normalizerRootPerm n a
  rw [ha] at hr
  have hconj := (xM a).reflectionRepresentative_conj_eqOrInv (xM α) n hr.symm h
  have hm := p.modelRoot_simple M p.normalizedSimpleRootParametrizations a
  have hc : (xM a).reflectionRepresentative.point = (p.titsNormalizerPoint a : rationalPoints G) := by
    symm
    have hq := (xM a).oppositeFactorPair_spec
    rw [hm] at hq
    change (p.normalizedSimpleRootParametrizations a).toRootParametrization.reflectionRepresentative.point = _
    rw [(p.normalizedSimpleRootParametrizations a).toRootParametrization.reflectionRepresentative_point_of_pair hq,
      (xM a).reflectionRepresentative_point, hm]
    rfl
  rw [hc, MulAut.conj_apply] at hconj
  let t := n * p.titsNormalizerPoint a * n⁻¹
  have ht : t ∈ p.titsNormalizer :=
    p.titsNormalizer.mul_mem (p.titsNormalizer.mul_mem hn (p.titsNormalizerPoint_mem a))
      (p.titsNormalizer.inv_mem hn)
  rcases hconj.symm with h | h
  · rw [show (xM α).reflectionRepresentative.normalizerPoint = t from Subtype.ext h]
    exact ht
  · rw [show (xM α).reflectionRepresentative.normalizerPoint = t⁻¹ from Subtype.ext h]
    exact p.titsNormalizer.inv_mem ht

/-- Every split pinning admits a Chevalley system whose simple coordinates have the pinned
normalization. -/
theorem exists_chevalleySystem (m : p.NormalizedSimpleRootParametrizations) :
    ∃ x : ∀ α, p.RootParametrization α, p.IsChevalleySystem x ∧
      ∀ a : p.base.support, (x a).unitPoint = (m a).unitPoint := by
  let M := p.chevalleyGroup
  refine ⟨p.modelRootParametrization M, ⟨?_, ?_⟩, p.modelRoot_simple M m⟩
  · intro α α' hα'
    have he : α' = negIndex p.rootDatum α := p.rootDatum.root.injective
      (hα'.trans (by rw [negIndex_apply, p.rootDatum.root_reflectionPerm,
        p.rootDatum.reflection_apply_self]))
    subst α'
    exact p.modelRoot_opposite M α
  · intro α β β' hβ'
    let x := p.modelRootParametrization M
    let n := (x α).reflectionRepresentative.normalizerPoint
    have h := conj_rootPoints_of_mem_titsNormalizer (p.modelRoot_conj_simple M)
      (p.modelRoot_reflection_mem_titsNormalizer M α) β
    have he : p.normalizerRootPerm n β = β' := p.rootDatum.root.injective (by
      rw [root_normalizerRootPerm, (x α).reflectionRepresentative.weylAction_normalizerPoint, hβ'])
    change EqOrInv (MulAut.conj (n : rationalPoints G) (x β).unitPoint)
      (x (p.normalizerRootPerm n β)).unitPoint at h
    rwa [he] at h

end Langlands.GroupScheme.SplitPinning
