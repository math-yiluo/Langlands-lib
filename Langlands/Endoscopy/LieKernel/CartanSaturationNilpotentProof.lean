import Langlands.Endoscopy.LieKernel.CartanSaturationDilation

/-! # The nilpotent step of the saturation bound -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation
open LieAlgebra Module Set Filter MeasureTheory Weighted
open scoped _root_.Topology ENNReal NNReal

universe u v
variable {F : Type u} [Field F] {L : Type v} [LieRing L] [LieAlgebra F L] {W : Submodule F L}

/-- A box need not be mapped into itself. A point in the box which lies in
none of the scaled differences belongs to every scaled box. -/
private lemma cover_box (b : Basis (Fin (finrank F W)) F W) (m : Fin (finrank F W) → ℕ)
    (V : Set W) (a : F) :
    V ⊆ (⋂ n : ℕ, dilate b m (a ^ n) '' V) ∪
      ⋃ n : ℕ, dilate b m (a ^ n) '' (V \ dilate b m a '' V) := by
  intro x hx
  refine or_iff_not_imp_right.mpr fun h => mem_iInter.mpr fun n => ?_
  induction n with
  | zero => exact ⟨x, hx, by rw [pow_zero, dilate_one]⟩
  | succ n ih =>
    obtain ⟨y, hy, hxy⟩ := ih
    have hym : y ∈ dilate b m a '' V := by
      by_contra hn
      exact h (mem_iUnion.mpr ⟨n, y, ⟨hy, hn⟩, hxy⟩)
    obtain ⟨z, hz, rfl⟩ := hym
    exact ⟨z, hz, by rw [pow_succ, dilate_mul]; exact hxy⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F L] [TopologicalSpace L] [IsModuleTopology F L]
  [MeasurableSpace L] [BorelSpace L] {T : Submodule F L} {μ : Measure L} {ν : Measure T} {a : F}

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

variable (b : Basis (Fin (finrank F W)) F W) (m : Fin (finrank F W) → ℕ)

private lemma volume_dilate (σ : Measure W) [σ.IsAddHaarMeasure] {e : L}
    (hc : IsCompl (ad F L e).range W) (hs : ∑ i, m i = finrank F (ad F L e).range)
    (ha : a ≠ 0) (n : ℕ) (S : Set W) :
    σ (dilate b m (a ^ n) '' S) = jac a (2 * finrank F L - finrank F (ad F L e).range) n * σ S := by
  rw [show σ (dilate b m (a ^ n) '' S) = σ (dilationEquiv b m (pow_ne_zero n ha) '' S) from rfl,
    volume_equiv, show (dilationEquiv b m (pow_ne_zero n ha)).toLinearMap = dilate b m (a ^ n)
      from rfl, det_dilate b m hc hs, map_pow]
  rfl

private lemma null_core [Nontrivial L] (σ : Measure W) [σ.IsAddHaarMeasure] {e : L}
    (hc : IsCompl (ad F L e).range W) (hs : ∑ i, m i = finrank F (ad F L e).range)
    (ha : a ≠ 0) (hlt : absF a < 1) {V : Set W} (hV : IsCompact V) :
    σ (⋂ n : ℕ, dilate b m (a ^ n) '' V) = 0 := by
  let J := 2 * finrank F L - finrank F (ad F L e).range
  have hJ : J ≠ 0 := by
    have := (ad F L e).range.finrank_le
    have := Module.finrank_pos (R := F) (M := L)
    unfold J
    omega
  have hr : ENNReal.ofReal (absF a ^ J) < 1 :=
    ENNReal.ofReal_lt_one.mpr (pow_lt_one₀ ((absF).nonneg _) hlt hJ)
  have ht := ENNReal.Tendsto.mul_const (b := σ V)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (.inr hV.measure_ne_top)
  rw [zero_mul] at ht
  refine le_antisymm (ge_of_tendsto' ht fun n => ?_) bot_le
  refine (measure_mono (iInter_subset (fun n : ℕ => dilate b m (a ^ n) '' V) n)).trans_eq ?_
  rw [volume_dilate b m σ hc hs ha, jac, map_pow, ← pow_mul, Nat.mul_comm n,
    pow_mul, ENNReal.ofReal_pow (pow_nonneg ((absF).nonneg _) _)]

variable [CharZero F]

private lemma slice_bound [Nontrivial L] (σ : Measure W) [σ.IsAddHaarMeasure] {e h : L}
    (hc : IsCompl (ad F L e).range W) (hs : ∑ i, m i = finrank F (ad F L e).range)
    (hspan : (⨆ i : ℤ, (ad F L h).eigenspace (i : F)) = ⊤)
    (he : ⁅h, e⁆ = (2 : F) • e) (hw : ∀ i, ⁅h, (b i : L)⁆ = (-(m i : F)) • (b i : L))
    (ha : a ≠ 0) (hlt : absF a < 1) {V : Set W} (hV : IsCompact V)
    (B : Set T) :
    σ {w ∈ V | e + w.val ∈ sat F (T.subtype '' B)} ≤
    ∑' n : ℕ, jac a (2 * finrank F L - finrank F (ad F L e).range) n *
      σ {w ∈ V \ dilate b m a '' V | e + w.val ∈ sat F (T.subtype '' scaled (a ^ n)⁻¹ B)} := by
  let S (n : ℕ) := {w ∈ V \ dilate b m a '' V |
    e + w.val ∈ sat F (T.subtype '' scaled (a ^ n)⁻¹ B)}
  let U (n : ℕ) := dilate b m (a ^ n) '' S n
  have hsub : {w ∈ V | e + w.val ∈ sat F (T.subtype '' B)} ⊆
      (⋂ n : ℕ, dilate b m (a ^ n) '' V) ∪ ⋃ n : ℕ, U n := by
    rintro x ⟨hx, hxe⟩
    rcases cover_box b m V a hx with hx' | hx'
    · exact Or.inl hx'
    obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx'
    obtain ⟨g, hg, hg'⟩ := lift_dilate b m hspan he hw (pow_ne_zero n ha)
    rw [hg', sat_pullback B (pow_ne_zero n ha) hg] at hxe
    exact Or.inr (mem_iUnion.mpr ⟨n, y, ⟨hy, hxe⟩, rfl⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [null_core b m σ hc hs ha hlt hV, zero_add]
  refine (measure_iUnion_le U).trans_eq ?_
  exact tsum_congr fun n => volume_dilate b m σ hc hs ha n (S n)

omit [FiniteDimensional F L] [IsModuleTopology F L] [BorelSpace L] [CharZero F] in
private lemma trivial_bound [Subsingleton L] (T : Submodule F L) (μ : Measure L)
    [μ.IsAddHaarMeasure] (ν : Measure T) [ν.IsAddHaarMeasure] : Bound T μ ν univ := by
  have hf : μ univ ≠ ⊤ := (Set.finite_univ (α := L)).isCompact.measure_ne_top
  have hf' : ν univ ≠ ⊤ := (Set.finite_univ (α := T)).isCompact.measure_ne_top
  have hn : ν univ ≠ 0 := (isOpen_univ.measure_pos ν univ_nonempty).ne'
  refine ⟨(μ univ / ν univ).toNNReal, fun B δ hB => ?_⟩
  rcases B.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [h, sat]
  have hb : B = univ := eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
  have hd : δ = 1 := by
    rw [← (hB.2.2 y hy).2, lieDiscriminantFactor, lieDiscriminant,
      LinearMap.det_eq_one_of_subsingleton, map_one, Real.sqrt_one]
  rw [hb, hd, ENNReal.coe_toNNReal (ENNReal.div_ne_top hf hn), ENNReal.ofReal_one, mul_one,
    ENNReal.div_mul_cancel hn hf']
  exact measure_mono (subset_univ _)

variable [ν.IsAddHaarMeasure]

private lemma nilpotent_step [Nontrivial L] [IsKilling F L]
    (hslice : LieTrace.NormalSliceStatement.{u,v}) (hint : LieTrace.IntegralSl2WeightsStatement.{u,v})
    (hchart : SliceChart T μ) (hnon : ∀ z : L, ¬ IsNilpotent (ad F L z) → ∃ K ∈ 𝓝 z, Bound T μ ν K)
    {e : L} (hnil : IsNilpotent (ad F L e))
    (hr : finrank F (ad F L e).range ≤ finrank F L - finrank F T)
    (ih : ∀ z : L, finrank F (ad F L e).range < finrank F (ad F L z).range →
      ∃ K ∈ 𝓝 z, Bound T μ ν K) : ∃ K ∈ 𝓝 e, Bound T μ ν K := by
  obtain ⟨h, W, hspan, he, hc, ⟨b, m, hw⟩, hj⟩ := exists_grade hslice hint hnil
  have hs := transverse_weight_sum he hc b m hw
  have := HarmonicAnalysis.locallyCompactSpace_of_finiteDimensional F W
  have := HarmonicAnalysis.t2Space_of_finiteDimensional F W
  have := IsModuleTopology.isTopologicalAddGroup F W
  let σ : Measure W := Measure.addHaar
  let a := LocalField.uniformizer F
  have ha : a ≠ 0 := LocalField.uniformizer_ne_zero F
  have hlt : absF a < 1 := by
    rw [show a = LocalField.uniformizer F from rfl, LocalField.residueNormalizedAbsoluteValue_uniformizer,
      zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  obtain ⟨V, hV, hVo, hV0, hVU, c, _, hbox⟩ := hchart e W hc σ _ hj
  let D := V \ dilate b m a '' V
  have hDo : IsOpen (dilate b m a '' V) := by
    let f := dilationEquiv b m ha
    have hset : dilate b m a '' V = f.symm ⁻¹' V := by
      ext x
      change (∃ y ∈ V, f y = x) ↔ f.symm x ∈ V
      exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [LinearEquiv.symm_apply_apply],
        fun hy => ⟨_, hy, LinearEquiv.apply_symm_apply _ _⟩⟩
    rw [hset]
    exact hVo.preimage (IsModuleTopology.continuous_of_linearMap f.symm.toLinearMap)
  obtain ⟨K, hK, hKD, _, hKDvol⟩ := hbox D sdiff_subset (hV.diff hDo)
  have hjump : ∀ z ∈ K, IsNilpotent (ad F L z) →
      finrank F (ad F L e).range < finrank F (ad F L z).range := by
    intro z hz
    obtain ⟨_, ⟨w, hwD, rfl⟩, g, _, rfl⟩ := hKD hz
    intro hn
    have hw0 : w ≠ 0 := fun heq => hwD.2 ⟨0, hV0, by rw [map_zero, heq]⟩
    rw [rank_ad_map]
    exact hVU hwD.1 hw0 (nilpotent_ad_of_map g _ hn)
  have hloc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, Bound T μ ν U := by
    intro z hz
    by_cases hn : IsNilpotent (ad F L z)
    · exact ih z (hjump z hz hn)
    exact hnon z hn
  obtain ⟨C, hC⟩ := summedBound_of_annulus hK ha hlt hr hloc hjump
  obtain ⟨U, -, -, hu, huvol⟩ := hbox V (Subset.refl _) hV
  refine ⟨U, hu (hVo.mem_nhds hV0), C, fun B δ hB => ?_⟩
  rw [huvol B δ hB]
  refine le_trans (mul_le_mul_right (slice_bound b m σ hc hs hspan he hw ha hlt hV B) _)
    (le_trans ?_ (hC B δ hB))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [hKDvol _ _ (hB.scaled (inv_ne_zero (pow_ne_zero n ha))), mul_left_comm]

/-- Descend in the adjoint rank. Above the generic rank the saturation is
locally empty. On the slice annulus every nilpotent has strictly larger rank. -/
theorem nilpotentDescent : NilpotentDescentStatement.{u,v} := by
  intro hslice hint F _ _ _ _ _ L _ _ _ _ _ _ _ _ T _ μ _ ν _ hchart hnon z
  cases subsingleton_or_nontrivial L with
  | inl h => exact ⟨univ, univ_mem, trivial_bound T μ ν⟩
  | inr h =>
    induction z using (measure (fun x : L => finrank F L - finrank F (ad F L x).range)).wf.induction with
    | h e ih =>
      by_cases hn : IsNilpotent (ad F L e)
      · by_cases hr : finrank F (ad F L e).range ≤ finrank F L - finrank F T
        · refine nilpotent_step hslice hint hchart hnon hn hr (fun y hy => ih y ?_)
          change finrank F L - finrank F (ad F L y).range < finrank F L - finrank F (ad F L e).range
          have := (ad F L y).range.finrank_le
          omega
        · exact bound_of_high_rank μ ν (lt_of_not_ge hr)
      exact hnon e hn

end Langlands.Endoscopy.LieKernel.CartanSaturation
