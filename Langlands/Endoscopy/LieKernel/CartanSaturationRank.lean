import Langlands.Endoscopy.LieKernel.CartanSaturationScaling
import Langlands.Endoscopy.LieKernel.CartanCompactnessProof
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.BaseChange.AuxiliaryTransferInvariance

/-! # Rank and nonzero homogeneous invariants on a saturation -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation
open Weighted LieAlgebra Module Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal

universe u v
variable {F : Type u} [Field F] {L : Type v} [LieRing L] [LieAlgebra F L]

lemma rank_ad_map (g : L ≃ₗ⁅F⁆ L) (x : L) :
    finrank F (ad F L (g x)).range = finrank F (ad F L x).range := by
  have hr : (ad F L (g x)).range = (ad F L x).range.map g.toLinearEquiv.toLinearMap := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨_, ⟨g.symm y, rfl⟩, ?_⟩
      change g ⁅x, g.symm y⁆ = ⁅g x, y⁆
      rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨g y, (g.map_lie x y).symm⟩
  rw [hr, LinearEquiv.finrank_map_eq]

lemma nilpotent_ad_of_map (g : L ≃ₗ⁅F⁆ L) (x : L) (hx : IsNilpotent (ad F L (g x))) :
    IsNilpotent (ad F L x) := by
  have h : ad F L x = g.symm.toLinearEquiv.conjRingEquiv (ad F L (g x)) := by
    apply LinearMap.ext
    intro y
    change ⁅x, y⁆ = g.symm ⁅g x, g y⁆
    rw [← LieEquiv.map_lie, LieEquiv.symm_apply_apply]
  rw [h]
  exact hx.map _

variable [FiniteDimensional F L]

lemma coeff_ad_smul (x : L) {c : F} (hc : c ≠ 0) (i : ℕ) :
    (ad F L (c • x)).charpoly.coeff i =
      (ad F L x).charpoly.coeff i * c ^ (finrank F L - i) := by
  let b := finBasis F L
  rw [map_smul, ← LinearMap.charpoly_toMatrix (c • ad F L x) b, map_smul,
    BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots hc,
    Polynomial.coeff_scaleRoots, LinearMap.charpoly_toMatrix, LinearMap.charpoly_natDegree]

lemma exists_coeff_ne_zero {z : L} (hz : ¬ IsNilpotent (ad F L z)) :
    ∃ i < finrank F L, (ad F L z).charpoly.coeff i ≠ 0 := by
  by_contra! h
  let A := ad F L z
  have heq : A.charpoly = Polynomial.X ^ finrank F L := by
    ext i
    rw [Polynomial.coeff_X_pow]
    rcases lt_trichotomy i (finrank F L) with hi | rfl | hi
    · simpa [hi.ne, hi.ne'] using h i hi
    · simpa only [LinearMap.charpoly_natDegree, ite_true] using A.charpoly_monic.coeff_natDegree
    · simp only [hi.ne', ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact hi)
  apply hz
  refine ⟨finrank F L, ?_⟩
  have hA := A.aeval_self_charpoly
  rw [heq, map_pow, Polynomial.aeval_X] at hA
  exact hA

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace L] [IsModuleTopology F L]

/-- A right inverse onto the range and a projection back onto it give an
invertible compression in a neighbourhood of the base point. -/
lemma eventually_rank_ge (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : Type v} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [TopologicalSpace L] [IsModuleTopology F L] (z : L) :
    ∀ᶠ y in 𝓝 z, finrank F (ad F L z).range ≤ finrank F (ad F L y).range := by
  let A := ad F L z
  let R := A.range
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨p, hp⟩ := R.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr R.subtype_injective)
  let D : L → End F R := fun y => p.comp ((ad F L y).comp s)
  have hD : D z = 1 := by
    apply LinearMap.ext
    intro x
    have h : A (s x) = (x : L) := congrArg Subtype.val (LinearMap.congr_fun hs x)
    have h' : D z x = x := by
      change p (A (s x)) = x
      rw [h]
      exact LinearMap.congr_fun hp x
    exact h'
  let b := finBasis F R
  have hd : Continuous fun y => LinearMap.det (D y) := by
    simp_rw [← LinearMap.det_toMatrix b]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    refine (IsModuleTopology.continuous_of_linearMap
      ((b.coord i).comp (p.comp (-(ad F L (s (b j))))))).congr fun y => ?_
    simp only [LinearMap.toMatrix_apply, D, LinearMap.comp_apply, LinearMap.neg_apply,
      ad_apply, lie_skew, Basis.coord_apply]
  have hne : LinearMap.det (D z) ≠ 0 := by rw [hD, map_one]; exact one_ne_zero
  have := BruhatTits.localField_t2Space F
  filter_upwards [hd.continuousAt.eventually_ne hne] with y hy
  have hi : Function.Injective (D y) := LinearMap.ker_eq_bot.mp
    (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hy))
  apply LinearMap.finrank_le_finrank_of_injective (f := (ad F L y).rangeRestrict.comp s)
  intro u v huv
  apply hi
  exact congrArg p (congrArg Subtype.val huv)

omit [IsModuleTopology F L] in
lemma rank_sat {T : Submodule F L} {B : Set T} {δ : ℝ} (hB : Regular T B δ)
    {z : L} (hz : z ∈ sat F (T.subtype '' B)) :
    finrank F (ad F L z).range = finrank F L - finrank F T := by
  obtain ⟨_, ⟨y, hy, rfl⟩, g, -, rfl⟩ := hz
  rw [rank_ad_map]
  change finrank F (ad F L y.val).range = _
  have h := (ad F L y.val).finrank_range_add_finrank_ker
  rw [(hB.2.2 y hy).1] at h
  omega

variable [MeasurableSpace L]

lemma bound_of_high_rank {T : Submodule F L} (μ : Measure L) (ν : Measure T) {z : L}
    (hz : finrank F L - finrank F T < finrank F (ad F L z).range) :
    ∃ K ∈ 𝓝 z, Bound T μ ν K := by
  let K := {y : L | finrank F (ad F L z).range ≤ finrank F (ad F L y).range}
  refine ⟨K, eventually_rank_ge F z, 0, ?_⟩
  intro B δ hB
  have he : K ∩ sat F (T.subtype '' B) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hz.not_ge ((show finrank F (ad F L z).range ≤ _ from hx.1).trans_eq (rank_sat hB hx.2))
  rw [he, measure_empty]
  exact bot_le

end Langlands.Endoscopy.LieKernel.CartanSaturation
