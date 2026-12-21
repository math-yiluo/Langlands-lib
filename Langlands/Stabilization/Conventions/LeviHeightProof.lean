import Langlands.Stabilization.Conventions.LeviHeight

/-! # Projection and finite-set correction of Levi heights -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints GroupScheme

universe u

variable {k : Type u} [Field k] [NumberField k]
  {M : GroupScheme (Spec (CommRingCat.of k))} [IsAffine M.X.left]

private theorem projected_eq (χ : rationalCharacters M) (x : AdelicGroupPoints k M)
    (i : Place k) : projectedLocalLog χ x i =
      characterLog k M (ofPlace k M i (atPlace k M i x)) χ := by
  rw [projectedLocalLog, characterLog_apply, characterNorm_ofPlace]

omit [IsAffine M.X.left] in
private theorem sum_projected (χ : rationalCharacters M) (x : AdelicGroupPoints k M) :
    (Function.HasFiniteSupport fun v : FinitePlace k => projectedLocalLog χ x (.inr v)) ∧
    (∑ w : NumberField.InfinitePlace k, projectedLocalLog χ x (.inl w)) +
      (∑ᶠ v : FinitePlace k, projectedLocalLog χ x (.inr v)) = characterLog k M x χ := by
  classical
  let a (i : Place k) := ((localCharacterNorm k M χ.toMul i (atPlace k M i x) : ℝ≥0) : ℝ)
  have ha (i : Place k) : a i ≠ 0 := by
    dsimp only [a]
    exact_mod_cast (localCharacterNorm k M χ.toMul i (atPlace k M i x)).ne_zero
  have hf : Function.HasFiniteMulSupport fun v : FinitePlace k => a (.inr v) := by
    simp only [a, coe_localCharacterNorm_atFinitePlace]
    exact NumberField.FiniteAdeleRing.hasFiniteMulSupport_norm
      (ideleProductEquiv k (character k M χ.toMul x)).2
  have hs : Function.support (fun v : FinitePlace k => Real.log (a (.inr v))) ⊆
      Function.mulSupport (fun v : FinitePlace k => a (.inr v)) := by
    intro v hv h
    exact hv (congrArg Real.log h |>.trans Real.log_one)
  refine ⟨Set.Finite.subset hf hs, ?_⟩
  rw [characterLog_apply, coe_characterNorm_eq_prod_localCharacterNorm]
  change (∑ w : NumberField.InfinitePlace k, Real.log (a (.inl w))) +
    (∑ᶠ v : FinitePlace k, Real.log (a (.inr v))) =
    Real.log ((∏ w : NumberField.InfinitePlace k, a (.inl w)) * ∏ᶠ v : FinitePlace k, a (.inr v))
  rw [finprod_eq_prod _ hf, finsum_eq_sum_of_support_subset _
    (show Function.support (fun v : FinitePlace k => Real.log (a (.inr v))) ⊆
      ↑(Set.Finite.toFinset hf) from fun _ hv => (Set.Finite.mem_toFinset hf).mpr (hs hv))]
  have hinf : ∀ w ∈ (Finset.univ : Finset (NumberField.InfinitePlace k)), a (.inl w) ≠ 0 :=
    fun w _ => ha _
  have hfin : ∀ v ∈ Set.Finite.toFinset hf, a (.inr v) ≠ 0 := fun v _ => ha _
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr hinf) (Finset.prod_ne_zero_iff.mpr hfin),
    Real.log_prod hinf, Real.log_prod hfin]

private theorem omitted_sum (χ : rationalCharacters M) (S : Finset (FinitePlace k))
    (x z : AdelicGroupPoints k M)
    (K : ∀ v : FinitePlace k, Subgroup (PlaceGroupPoints k M (.inr v)))
    (hK : ∀ v ∉ S, IsCompact (K v : Set (PlaceGroupPoints k M (.inr v))))
    (hx : ∀ v ∉ S, atPlace k M (.inr v) (x * z⁻¹) ∈ K v) :
    (∑ᶠ v ∈ (S : Set (FinitePlace k))ᶜ, projectedLocalLog χ x (.inr v)) =
    -∑ᶠ v ∈ (S : Set (FinitePlace k))ᶜ, projectedLocalLog χ z⁻¹ (.inr v) := by
  rw [finsum_mem_def, finsum_mem_def, ← finsum_neg_distrib]
  apply finsum_congr
  intro v
  by_cases hv : v ∈ (S : Set (FinitePlace k))ᶜ
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, projected_eq, projected_eq]
    have hz := characterLog_eq_zero_on_compactSubgroup k M
      ((K v).map (ofPlace k M (.inr v))) ((hK v hv).image (continuous_ofPlace k M _))
      (Subgroup.mem_map_of_mem (ofPlace k M (.inr v)) (hx v hv))
    rw [map_mul, map_mul, characterLog_mul] at hz
    exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun hz χ)
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, neg_zero]

/-- The MW height on invariant characters equals the adelic character logarithm,
including the finite-set formula with its correction at omitted places. -/
theorem leviHeight : LeviHeightStatement.{u} := by
  intro k _ _ M _ δ x
  refine ⟨?_, fun χ => projected_eq χ x, fun χ => (sum_projected χ x).1,
    fun χ => (sum_projected χ.val x).2, ?_, ?_, ?_, ?_⟩
  · intro χ
    rw [characterLog_apply, Real.exp_log]
    exact_mod_cast (pos_iff_ne_zero.mpr (characterNorm k M χ.toMul x).ne_zero)
  · intro χ
    unfold mwLeviLog
    rw [(sum_projected _ _).2, (sum_projected _ _).2, characterLog_map]
    change characterLog k M x (characterRestrict δ.hom χ.val) = _
    rw [χ.property]
  · intro χ y
    unfold mwLeviLog
    rw [(sum_projected _ _).2, (sum_projected _ _).2, characterLog_mul, characterLog_rational,
      add_zero]
  · intro S z K hK hx χ
    have hf := (sum_projected χ.val x).1
    have h := finsum_mem_union' (f := fun v => projectedLocalLog χ.val x (.inr v))
      (disjoint_compl_right (a := (S : Set (FinitePlace k))))
      (Set.Finite.inter_of_right hf _) (Set.Finite.inter_of_right hf _)
    rw [Set.union_compl_self, finsum_mem_univ, finsum_mem_coe_finset,
      omitted_sum χ.val S x z K hK hx] at h
    rw [mwFiniteLog, ← (sum_projected χ.val x).2, h, ← add_assoc, sub_eq_add_neg]
  · intro χ
    refine ⟨?_, (sum_projected χ x).2⟩
    change characterRestrict (𝟙 M) χ = χ
    rw [characterRestrict_id]
    rfl

end Langlands.Stabilization.Conventions
