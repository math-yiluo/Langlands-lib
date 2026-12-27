import Langlands.Endoscopy.Weighted.PinnedCellCorrection
import Langlands.Endoscopy.Weighted.IntegralUnitSteps
import Langlands.Endoscopy.Weighted.SimpleRootPair

/-! # The nonunit part of the pinned correction for one pair of roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open Ngo Geometry.Building SplitIntegralPinning LocalGalois PinnedTransition
open GroupScheme.GaloisPointComparison GroupScheme.CocharacterUniformizer
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000
open LocalGalois.Separable PositiveRootWord KostantTransition
open scoped Classical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
local notation "P" => C.P.toSplitPinning
local notation "B" => Lie.affineBaseChangeEquiv F (SeparableClosure F) C.M (SeparableClosure F)
local notation "opp" => C.P.toSplitPinning.rootDatum.reflectionPerm
variable {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}
    {i : D.I} {d : ℝ} {z : RegularCartan C.P.toSplitPinning}

namespace LocalLevi

/-- Orient the exceptional pair by the positive system of the Levi pinning. -/
structure PositiveException (C : LocalLevi π ρ S) (z : RegularCartan C.P.toSplitPinning)
    (x : SeparableClosure F) (a : C.P.toSplitPinning.rootIndex) : Prop where
  positive : C.P.toSplitPinning.base.IsPos a
  value : (z.value a : K) = x ∨ (z.value a : K) = -x
  exceptional : ν (z.value a : K) ≠ 0
  unit (j : C.P.toSplitPinning.rootIndex) : j ≠ a →
    j ≠ C.P.toSplitPinning.rootDatum.reflectionPerm a a → ν (z.value j : K) = 0

private theorem opposite_value (he : z.x = C.L.coordinates Z) (a : (P).rootIndex) :
    (z.value (opp a a) : K) = -(z.value a : K) := by
  have h (j : (P).rootIndex) : (z.value j : K) = Z (D.datum.root (C.L.index j)) := by
    change z.x (toralLinear K ((P).rootDatum.root j)) = _
    rw [he, ← C.L.root, C.L.coordinates_apply]
  have hn : D.datum.root (C.L.index (opp a a)) = -D.datum.root (C.L.index a) := by
    apply C.L.weight.injective
    rw [map_neg, C.L.root, C.L.root, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  rw [h, h, hn, map_neg]

theorem exists_positiveException (he : z.x = C.L.coordinates Z) (ht : ToralPoint.OnePair F Z S i d) :
    ∃ a, C.PositiveException z (Z (D.datum.root i)) a := by
  let j := C.L.index.symm ⟨i, ht.mem⟩
  let k := opp j j
  have hj : (C.L.index j).val = i := congrArg Subtype.val (C.L.index.apply_symm_apply _)
  have hk : (C.L.index k).val = D.datum.reflectionPerm i i := by
    apply D.datum.root.injective
    apply C.L.weight.injective
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, ← hj,
      map_neg, C.L.root, C.L.root, show k = opp j j from rfl,
      RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have h (l : (P).rootIndex) : (z.value l : K) = Z (D.datum.root (C.L.index l)) := by
    change z.x (toralLinear K ((P).rootDatum.root l)) = _
    rw [he, ← C.L.root, C.L.coordinates_apply]
  have hv : (z.value j : K) = Z (D.datum.root i) := by rw [h, hj]
  have hx : ν (z.value j : K) ≠ 0 := by
    rw [hv, ht.order, ← WithTop.coe_zero, ne_eq, WithTop.coe_inj]
    exact ht.pos.ne'
  have hu (l : (P).rootIndex) (hn : l ≠ j) (hn' : l ≠ k) : ν (z.value l : K) = 0 := by
    rw [h]
    exact ht.unit _ (C.L.index l).property
      (fun e => hn (C.L.index.injective (Subtype.ext (e.trans hj.symm))))
      (fun e => hn' (C.L.index.injective (Subtype.ext (e.trans hk.symm))))
  by_cases hp : (P).base.IsPos j
  · exact ⟨j, hp, Or.inl hv, hx, hu⟩
  have hkj : opp k k = j := by
    apply (P).rootDatum.root.injective
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      show k = opp j j from rfl, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      neg_neg]
  have hkv : (z.value k : K) = -(z.value j : K) := opposite_value he j
  refine ⟨k, (RootPairing.Base.IsPos.neg_iff_not (P).base j).mpr hp,
    Or.inr (hkv.trans (congrArg Neg.neg hv)), ?_, fun l h₁ h₂ => hu l ?_ h₁⟩
  · rwa [hkv, AddValuation.map_neg]
  · rwa [hkj] at h₂

open private KostantTransition.roots_eq from Langlands.Endoscopy.Weighted.KostantCorrectionWords

theorem mem_correctionRoots_iff (σ : Gal(K/F)) (w : (P).rootDatum.weylGroup)
    (a : (P).rootIndex) : a ∈ correctionRoots P w ↔
      (P).base.IsPos a ∧ ¬ (P).base.IsPos ((C.correctedPermutation σ w).symm a) := by
  let _ := Fintype.ofFinite (P).rootIndex
  rw [KostantTransition.roots_eq, mem_inversionRoots, correctedPermutation, Equiv.symm_trans_apply]
  have h := LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based
    (P).base (C.P.galoisAction σ) (C.levi.pinned σ).based
    ((C.P.galoisAction σ).indexEquiv.symm (w.val.indexEquiv.symm a))
  rw [Equiv.apply_symm_apply] at h
  simp only [h]

variable {a : C.P.toSplitPinning.rootIndex}

theorem PositiveException.mem_iff (he : z.x = C.L.coordinates Z)
    (ha : C.PositiveException z (Z (D.datum.root i)) a) (σ : Gal(K/F))
    (w : (P).rootDatum.weylGroup)
    (hv : ∀ j, σ (z.value j : K) = (z.value (C.correctedPermutation σ w j) : K)) :
    a ∈ correctionRoots P w ↔ σ (Z (D.datum.root i)) ≠ Z (D.datum.root i) := by
  let j := (C.correctedPermutation σ w).symm a
  have hj : σ (z.value j : K) = (z.value a : K) := by
    unfold j
    rw [hv, Equiv.apply_symm_apply]
  have hpair : j = a ∨ j = opp a a := by
    by_contra! hn
    have h0 := ha.exceptional
    rw [← hj, LocalField.algebraicExtensionAddValuation_invariant] at h0
    exact h0 (ha.unit j hn.1 hn.2)
  have heq : σ (Z (D.datum.root i)) = Z (D.datum.root i) ↔ σ (z.value a : K) = (z.value a : K) := by
    rcases ha.value with h | h <;> simp only [h, map_neg, neg_inj]
  rw [mem_correctionRoots_iff σ, and_iff_right ha.positive, ne_eq, heq]
  change ¬ (P).base.IsPos j ↔ _
  rcases hpair with h | h
  · rw [h] at hj ⊢
    simp only [ha.positive, hj, not_true_eq_false]
  · rw [h] at hj ⊢
    rw [opposite_value he, map_neg] at hj
    have hn : ¬ (P).base.IsPos (opp a a) := fun hp =>
      (RootPairing.Base.IsPos.neg_iff_not (P).base a).mp hp ha.positive
    refine iff_of_true hn (fun hf => ?_)
    rw [hf] at hj
    exact (mul_ne_zero (PinnedOrbit.two_ne_zero C.weylM a) (z.value a).ne_zero)
      (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hj)

/-- The oriented coroot factor on the Galois elements switching the two
values. Its value is one on the stabilizer of the root value. -/
def exceptionalFactor (C : LocalLevi π ρ S) (a : C.P.toSplitPinning.rootIndex)
    (s : (SeparableClosure F)ˣ) (σ : Gal(K/F)) : Points K C.M :=
  if σ (s : K) = s then 1 else
    Lie.affineBaseChangeEquiv F K C.M K
      (cartanCoroot C.P.toSplitPinning a s ≫ C.P.toSplitPinning.inclusion.hom.hom)

private theorem other_factors_mem (A : C.ToralModel)
    (ha : C.PositiveException z (Z (D.datum.root i)) a)
    (t : Finset (P).rootIndex) (ht : ∀ j ∈ t, (P).base.IsPos j) (hn : a ∉ t) :
    B ((∏ j ∈ t, cartanCoroot P j (z.value j)) ≫ (P).inclusion.hom.hom) ∈
      modelPoints A.levi := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, MonObj.one_comp, map_one]; exact one_mem _
  | @insert j t hj ih =>
    have hj' := ht j (Finset.mem_insert_self _ _)
    have hu := ha.unit j (fun h => hn (h ▸ Finset.mem_insert_self _ _)) (by
      intro hjopp
      rw [hjopp] at hj'
      exact (RootPairing.Base.IsPos.neg_iff_not (P).base a).mp hj' ha.positive)
    rw [Finset.prod_insert hj, MonObj.mul_comp, map_mul]
    exact mul_mem (A.coroot_mem j _ hu)
      (ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
        (fun h => hn (Finset.mem_insert_of_mem h)))

theorem PositiveException.integral_remainder (A : C.ToralModel)
    (he : z.x = C.L.coordinates Z) (ha : C.PositiveException z (Z (D.datum.root i)) a)
    (σ : Gal(K/F)) (w : (P).rootDatum.weylGroup)
    (hv : ∀ j, σ (z.value j : K) = (z.value (C.correctedPermutation σ w j) : K)) :
    (C.exceptionalFactor a (z.value a) σ)⁻¹ * B (cartanCorrection P z w) ∈
      modelPoints A.levi := by
  have ht (j) (hj : j ∈ correctionRoots P w) :=
    ((mem_correctionRoots_iff σ w j).mp hj).1
  have hm : a ∈ correctionRoots P w ↔ σ (z.value a : K) ≠ (z.value a : K) := by
    rw [ha.mem_iff he σ w hv]
    rcases ha.value with h | h <;> simp only [h, map_neg, ne_eq, neg_inj]
  rw [exceptionalFactor, cartanCorrection]
  split_ifs with hs
  · rw [inv_one, one_mul]
    exact other_factors_mem A ha _ ht (fun h => hm.mp h hs)
  · rw [← Finset.mul_prod_erase _ _ (hm.mpr hs), MonObj.mul_comp, map_mul, inv_mul_cancel_left]
    exact other_factors_mem A ha _ (fun j hj => ht j (Finset.mem_of_mem_erase hj))
      (Finset.notMem_erase _ _)

end LocalLevi

namespace LocalLieFamily
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

theorem simpleLifts_mem (h : U.Integral) (A : C.ToralModel) (l : List (P).base.support) :
    B (l.map U.r.simpleLift).prod ∈ modelPoints A.levi := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, map_one]; exact one_mem _
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul,
      PinnedWord.simpleLift_eq U.r (PinnedOrbit.two_ne_zero C.weylM a.val) a]
    refine mul_mem ?_ ih
    change B (representative U.r a) ∈ modelPoints A.levi
    let x := LocalSplitCell.weylPoint (U.r.pos a) (U.r.neg a)
    have he : B (representative U.r a) = baseChangeCoeffEquiv F K C.M x := by
      rw [representative, constantPoint_eq_sectionsCoeffEquiv]
      apply Over.OverMorphism.ext
      rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeCoeffEquiv_left]
    rw [he, modelPoints, IntegralModel.mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply]
    exact U.weyl_mem h A a

/-- At a single exceptional root pair, the entire nonunit correction is
accounted for by a single oriented coroot on the switching elements. -/
theorem singleRootDefect (h : U.Integral) (A : C.ToralModel) (hz : toralOrbit S Z = b.val)
    (ht : ToralPoint.OnePair F Z S i d) :
    ∃ (g : Points K C.M) (z : RegularCartan P) (a : (P).rootIndex),
      C.Diagonalizes (U.y b) Z g ∧ z.x = C.L.coordinates Z ∧
      C.PositiveException z (Z (D.datum.root i)) a ∧
      (∀ τ ∈ separableInertia F, (∀ x, τ (Z x) = Z x) → τ • g = g) ∧
      ∀ σ : Gal(K/F), (C.exceptionalFactor a (z.value a) σ)⁻¹ * (g * (σ • g)⁻¹) ∈
        modelPoints A.levi := by
  obtain ⟨g, z, hg, he, hi, hw⟩ := U.pinned_correction hz
  obtain ⟨a, ha⟩ := LocalLevi.exists_positiveException he ht
  refine ⟨g, z, a, hg, he, ha, hi, fun σ => ?_⟩
  obtain ⟨w, hv, hc⟩ := hw σ
  obtain ⟨l, hl⟩ := reduced_exists P w
  rw [hc l hl, KostantRootMaps.correction, map_mul, ← mul_assoc]
  exact mul_mem (ha.integral_remainder A he σ w hv) (U.simpleLifts_mem h A l)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
