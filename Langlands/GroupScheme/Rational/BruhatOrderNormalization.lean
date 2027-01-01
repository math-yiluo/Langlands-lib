import Langlands.GroupScheme.Rational.BruhatOrderProof
import Langlands.GroupScheme.Rational.GenericCentralizerProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.RelativeRootStandardCocharacter
import Langlands.GroupScheme.Dynamic.RootSystemDeterminantRestriction
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.Lie.SignedDynamicDimension
import Mathlib.Basic.Real.Basic

/-! # Normalizing the finite-field Bruhat sum -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Aubert.General.RationalPointFamily

namespace Langlands.GroupScheme

open RelativeRoot

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (i : T.toGrp ⟶ G)

/-- Total multiplicity of the positive relative roots. -/
def positiveRootDimension (ν : cocharacterLattice T) : ℕ :=
  ∑ᶠ α ∈ positiveRelativeRoots i ν, Module.finrank k (weightSpace i α)

set_option maxHeartbeats 600000 in
theorem finrank_unipotent_eq_positiveRootDimension [LocallyOfFiniteType G.X.hom]
    (hT : IsSplitTorus T.toGrp) (ν : cocharacterLattice T) :
    Module.finrank k (tangentSubmodule
      (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ i))) = positiveRootDimension i ν := by
  classical
  have hf := hT.finite_positiveRelativeRoots i ν
  have hSpan : tangentSubmodule (Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ i)) =
      ⨆ α ∈ hf.toFinset, weightSpace i α := by
    rw [tangentSubmodule_unipotent_eq_weightRegion hT]
    apply le_antisymm
    · refine iSup₂_le fun α hα => ?_
      by_cases h : weightSpace i α = ⊥
      · rw [h]
        exact bot_le
      have hn : α ≠ 0 := by
        rintro rfl
        simp at hα
      have hm : α ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨⟨hn, h⟩, hα⟩
      exact le_iSup₂_of_le α hm le_rfl
    · refine iSup₂_le fun α h => ?_
      have hp : 0 < latticePairing T α ν := (hf.mem_toFinset.mp h).2
      exact le_iSup₂_of_le α hp le_rfl
  have := Lie.finiteDimensional_lieKernel G
  rw [hSpan, positiveRootDimension, finsum_mem_eq_finite_toFinset_sum _ hf]
  exact Langlands.Plancherel.finrank_biSup_eq_sum
    (isInternal_weightSpace_of_isSplitTorus k G T hT i).submodule_iSupIndep hf.toFinset

variable [Mono i.hom.hom.left]

theorem positiveRootDimension_neg (hT : IsSplitTorus T.toGrp) (hR : HasRelativeRootSystem i)
    (ν : cocharacterLattice T) : positiveRootDimension i (-ν) = positiveRootDimension i ν := by
  classical
  unfold positiveRootDimension
  rw [finsum_mem_def, finsum_mem_def, ← finsum_comp_equiv (Equiv.neg (characterLattice T))]
  apply finsum_congr
  intro α
  have hneg : -α ∈ relativeRoots i ↔ α ∈ relativeRoots i :=
    ⟨fun h => neg_neg α ▸ hR.neg_mem_relativeRoots i hT h, hR.neg_mem_relativeRoots i hT⟩
  change Set.indicator _ _ (-α) = _
  simp only [Set.indicator, positiveRelativeRoots, Set.mem_ofPred_eq, hneg, map_neg,
    LinearMap.neg_apply, neg_neg, hR.finrank_weightSpace_neg hT]
  congr 1

omit [Mono i.hom.hom.left] in
theorem dimension_eq_of_torusCentralizer (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
    {Z : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom Z.X.hom]
    (z : Z ⟶ G) (hz : (torusCentralizer i).IsRepresentedBy z) :
    Lie.dimension G = positiveRootDimension i ν * 2 + Lie.dimension Z := by
  let := hG.smooth
  let := hi.isSplitSubtorus.mono
  have hT := hi.isSplitSubtorus.1
  have h := finrank_signed_dynamic_tangentSubmodules hT i ν
  rw [finrank_unipotent_eq_positiveRootDimension i hT,
    finrank_unipotent_eq_positiveRootDimension i hT,
    positiveRootDimension_neg i hT (relativeRootSystem k G hG T i hi),
    genericCentralizer k G hG T i hi ν hν, finrank_tangentSubmodule_eq_of_isRepresentedBy _ z hz] at h
  rw [← h, Nat.mul_two, add_right_comm]
  rfl

theorem schemeWeylCharacterAction_mem_roots (w : relativeWeylGroup i)
    {α : characterLattice T} (h : α ∈ relativeRoots i) :
    schemeWeylCharacterAction i w α ∈ relativeRoots i := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  exact weylAction_mapsTo_relativeRoots i n h

private theorem exists_sign_reversing (hT : IsSplitTorus T.toGrp) (hR : HasRelativeRootSystem i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν) :
    ∃ u : relativeWeylGroup i, ∀ α ∈ relativeRoots i,
      latticePairing T (schemeWeylCharacterAction i u α) ν < 0 ↔ 0 < latticePairing T α ν := by
  obtain ⟨n, hn⟩ := hR.exists_normalizerPoint_dominant i hT ν (-ν)
  have hpos (α : characterLattice T) (hα : α ∈ relativeRoots i) (hp : 0 < latticePairing T α ν) :
      latticePairing T (weylAction i n⁻¹ α) ν < 0 := by
    have h := hn α ⟨hα, hp⟩
    rw [latticePairing_cocharacterAut_normalizingAut, map_neg, neg_nonneg] at h
    exact lt_of_le_of_ne h (hν _ (weylAction_mapsTo_relativeRoots i n⁻¹ hα))
  refine ⟨QuotientGroup.mk n⁻¹, fun α hα => ?_⟩
  rw [schemeWeylCharacterAction_mk]
  refine ⟨fun h => ?_, hpos α hα⟩
  by_contra! hn'
  have h' := hpos (-α) (hR.neg_mem_relativeRoots i hT hα) (by
    rw [map_neg, LinearMap.neg_apply, neg_pos]
    exact lt_of_le_of_ne hn' (hν _ hα))
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_lt_zero] at h'
  exact h.not_gt h'

/-- Multiplying on the left by a chamber-reversing element complements
the weighted inversion number in the total positive multiplicity. -/
theorem exists_weightedInversionNumber_complement [LocallyOfFiniteType G.X.hom]
    (hT : IsSplitTorus T.toGrp) (hR : HasRelativeRootSystem i)
    (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν) :
    ∃ u : relativeWeylGroup i, ∀ w, weightedInversionNumber i ν (u * w) +
      weightedInversionNumber i ν w = positiveRootDimension i ν := by
  obtain ⟨u, hu⟩ := exists_sign_reversing i hT hR ν hν
  refine ⟨u, fun w => ?_⟩
  let D (v : relativeWeylGroup i) := {α ∈ positiveRelativeRoots i ν |
    latticePairing T (schemeWeylCharacterAction i v α) ν < 0}
  have hf (v) : (D v).Finite :=
    (hT.finite_positiveRelativeRoots i ν).subset fun _ h => h.1
  have hiff (α : characterLattice T) (hα : α ∈ relativeRoots i) :
      latticePairing T (schemeWeylCharacterAction i (u * w) α) ν < 0 ↔
        0 < latticePairing T (schemeWeylCharacterAction i w α) ν := by
    rw [map_mul, LinearEquiv.mul_apply]
    exact hu _ (schemeWeylCharacterAction_mem_roots i w hα)
  have hd : Disjoint (D (u * w)) (D w) := Set.disjoint_left.mpr fun α h h' =>
    h'.2.not_gt ((hiff α h.1.1).mp h.2)
  have he : D (u * w) ∪ D w = positiveRelativeRoots i ν := by
    apply Set.Subset.antisymm (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
    intro α hα
    rcases lt_or_gt_of_ne (hν _ (schemeWeylCharacterAction_mem_roots i w hα.1)) with h|h
    · exact Or.inr ⟨hα, h⟩
    · exact Or.inl ⟨hα, (hiff α hα.1).mpr h⟩
  unfold positiveRootDimension
  rw [← he, finsum_mem_union hd (hf _) (hf _)]
  rfl

private theorem normalized_sum {W : Type*} [Fintype W] [Group W] (L : W → ℕ)
    (q c : ℝ) (hq : q ≠ 0) (N r : ℕ) (u : W) (hu : ∀ w, L (u * w) + L w = N) :
    q ^ N * c * (∑ w, q ^ L w) / q ^ (N * 2 + r) = c / q ^ r * ∑ w, q⁻¹ ^ L w := by
  rw [← Equiv.sum_comp (Equiv.mulLeft u) (fun w => q ^ L w), Finset.mul_sum,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show Equiv.mulLeft u w = u * w from rfl, inv_pow, ← div_eq_mul_inv, div_div,
    div_eq_div_iff (pow_ne_zero _ hq) (mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hq))]
  rw [Nat.mul_two, pow_add, pow_add]
  calc
    _ = q ^ N * c * (q ^ L (u * w) * q ^ L w) * q ^ r := by ring
    _ = _ := by rw [← pow_add, hu]; ring

open scoped CategoryTheory.MonObj in
/-- The normalized order is the normalized order of the centralizer
times the weighted Weyl sum at the reciprocal field size. -/
theorem normalized_bruhatOrder [Finite k] (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)
    {Z : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom Z.X.hom]
    (z : Z ⟶ G) (hz : (torusCentralizer i).IsRepresentedBy z) :
    (Nat.card (rationalPoints G) : ℝ) / (Nat.card k : ℝ) ^ Lie.dimension G =
      (Nat.card (rationalPoints Z) : ℝ) / (Nat.card k : ℝ) ^ Lie.dimension Z *
        ∑ᶠ w : relativeWeylGroup i, (Nat.card k : ℝ)⁻¹ ^ weightedInversionNumber i ν w := by
  let := hG.smooth
  let := hG.finite_relativeWeylGroup i hi
  let := Fintype.ofFinite (relativeWeylGroup i)
  have hT := hi.isSplitSubtorus.1
  have hZ : Nat.card (RationalPoint.levi (CommGroupScheme.groupHom ν ≫ i)) =
      Nat.card (rationalPoints Z) := by
    unfold RationalPoint.levi
    rw [genericCentralizer k G hG T i hi ν hν]
    exact (Nat.card_congr (hz.pointsEquiv (Over.mk (𝟙 _))).toEquiv).symm
  obtain ⟨u, hu⟩ := exists_weightedInversionNumber_complement i hT
    (relativeRootSystem k G hG T i hi) ν hν
  rw [bruhatOrder k G hG T i hi ν hν, Dynamic.card_parabolic_eq,
    Dynamic.card_unipotent_eq_pow_finrank, finrank_unipotent_eq_positiveRootDimension i hT,
    hZ, dimension_eq_of_torusCentralizer i hG hi ν hν z hz,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  push_cast
  exact normalized_sum _ _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') _ _ u hu

end Langlands.GroupScheme
