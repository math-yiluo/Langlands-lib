import Langlands.Covering.KazhdanPatterson.KPJointCompactAverage

/-! # Compact restriction of the split average along conjugacy classes -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Global KTheory NumberField _root_.MeasureTheory Function Set
open scoped NNReal Classical Matrix.Norms.Operator
open private positiveUnitRoot positiveUnitPower from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "G" => (∀ v : I, (L) v)
local notation "d" => Module.finrank ℚ K * 2

/-- Recover the scalar parameter from the ratio of determinant radii at one place. -/
def splitParameter (x y : (L) P.place) : ℝ≥0ˣ :=
  (kpSplitLog.symm (Real.log (radius (modelIso P y)) - Real.log (radius (modelIso P x)))) ^ (d)

theorem continuous_splitParameter (x : (L) P.place) : Continuous (splitParameter P x) :=
  (kpSplitLog.symm.continuous.comp (((continuous_radius.comp (modelIso P).continuous).log
    (fun _ => (radius_pos _).ne')).sub continuous_const)).pow _

theorem splitParameter_mul_conj (x g : (L) P.place) (t : ℝ≥0ˣ) :
    splitParameter P x (splitScalar P.place t * (g⁻¹ * x * g)) = t := by
  have hc : radius (modelIso P (g⁻¹ * x * g)) = radius (modelIso P x) := by
    rw [map_mul, map_mul, radius_mul, radius_mul, mul_right_comm, ← radius_mul,
      ← map_mul, inv_mul_cancel, map_one, radius_one, one_mul]
  rw [splitParameter, modelIso_splitScalar, radius_dilate, hc,
    Real.log_mul (Real.exp_pos _).ne' (radius_pos _).ne', Real.log_exp, add_sub_cancel_right]
  change (kpSplitLog.symm (kpSplitLog (positiveUnitRoot (d) t))) ^ (d) = t
  rw [Homeomorph.symm_apply_apply]
  exact (positiveUnitPower _ (mul_ne_zero Module.finrank_pos.ne' (by decide : (2 : ℕ) ≠ 0))).right_inv t

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {C : KPTraceCoverData hζ 2 c} {he : Even n} {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
  {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ} [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)

include P in
private theorem compact_restriction_at (ha : HasCompactSupport a)
    (hT : ∀ v, MatchesSplitScalar (T v)) (x y : G) :
    ∃ S : Set ℝ≥0ˣ, IsCompact S ∧
      (∀ g : G, kpJointSplitSource (α.restrict S) a (g⁻¹ * x * g) =
        kpJointSplitSource α a (g⁻¹ * x * g)) ∧
      (∀ g : G, kpJointSplitSource (α.restrict S) a (fun v => (T v).point ((g⁻¹ * y * g) v)) =
        kpJointSplitSource α a (fun v => (T v).point ((g⁻¹ * y * g) v))) := by
  let e := positiveUnitPower n (NeZero.ne n)
  have hB := ha.isCompact.image (continuous_apply P.place)
  have hX := hB.image (continuous_splitParameter P (x P.place))
  have hY := ((T P.place).proper.isCompact_preimage hB).image
    (e.symm.continuous.comp (continuous_splitParameter P (y P.place)))
  refine ⟨_,hX.union hY,?_,?_⟩
  · intro g
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_contra h
    apply ht
    left
    exact ⟨_,mem_image_of_mem _ (subset_tsupport a h),splitParameter_mul_conj P _ _ t⟩
  · intro g
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_contra h
    apply ht
    right
    refine ⟨splitScalar P.place (t ^ n) * ((g⁻¹ * y * g) P.place), ?_, ?_⟩
    · rw [mem_preimage, (hT _).1]
      exact mem_image_of_mem _ (subset_tsupport a h)
    · change e.symm (splitParameter P (y P.place)
        (splitScalar P.place (t ^ n) * ((g P.place)⁻¹ * y P.place * g P.place))) = t
      rw [splitParameter_mul_conj]
      exact e.symm_apply_apply t

/-- One compact restriction works simultaneously on two prescribed conjugacy classes,
with point substitution on the second. -/
theorem compact_restriction (ha : HasCompactSupport a) (hT : ∀ v, MatchesSplitScalar (T v))
    (x y : G) : ∃ S : Set ℝ≥0ˣ, IsCompact S ∧
      (∀ g : G, kpJointSplitSource (α.restrict S) a (g⁻¹ * x * g) =
        kpJointSplitSource α a (g⁻¹ * x * g)) ∧
      (∀ g : G, kpJointSplitSource (α.restrict S) a (fun v => (T v).point ((g⁻¹ * y * g) v)) =
        kpJointSplitSource α a (fun v => (T v).point ((g⁻¹ * y * g) v))) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  rcases ArchimedeanPlaceModel.exists_model v with ⟨P,_⟩ | ⟨P,_⟩ <;>
    exact compact_restriction_at P α ha hT x y

end Langlands.KazhdanPatterson.KPArchRadial
