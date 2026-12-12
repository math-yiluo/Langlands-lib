import Langlands.AllFieldBZ.Group.GL.BlockModulusHaarProof
import Langlands.Representation.Parabolic.LeviCenterRestriction
import Langlands.Representation.Classification.ProductLeviTemperedExponentNecessityProof

/-! # Lower bounds for integrals over parabolic translates modulo the centre -/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.Classification.TemperedProduct

open GeneralLinear

section Packing

variable {G U : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]

/-- The number of distinct translates of the image of `K` controls the volume
of the parameter set in `U`, with the volume of the stabilizer as cost. -/
theorem packing (j : U →* G) (K : OpenSubgroup G)
    (H : Subgroup U) (hH : IsOpen (H : Set U))
    (hker : ∀ x : U, ∀ k ∈ K, (j x : G ⧸ Subgroup.center G) = k → x ∈ H)
    (ν : Measure U) [ν.IsHaarMeasure] (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
    (g : G) (A : Set U) (hA : IsCompact A)
    (f : G ⧸ Subgroup.center G → ℝ≥0∞) (b : ℝ≥0∞)
    (hf : ∀ x ∈ A, ∀ k ∈ K, b ≤ f (QuotientGroup.mk (g * j x * k))) :
    ν A * (b * μ (QuotientGroup.mk '' (K : Set G))) ≤
      ν (H : Set U) * ∫⁻ q, f q ∂μ := by
  classical
  let : DiscreteTopology (U ⧸ H) := QuotientGroup.discreteTopology hH
  let S : Set (U ⧸ H) := QuotientGroup.mk '' A
  have hS : S.Finite := (hA.image (QuotientGroup.continuous_mk)).finite_of_discrete
  let := hS.fintype
  choose r hr he using (fun i : S => i.property : ∀ i : S, ∃ u ∈ A, QuotientGroup.mk u = i.val)
  have hv : ν A ≤ ν (H : Set U) * Fintype.card S := by
    let W (i : S) := (fun x => (r i)⁻¹ * x) ⁻¹' (H : Set U)
    have hsub : A ⊆ ⋃ i, W i := by
      intro x hx
      let i : S := ⟨QuotientGroup.mk x, Set.mem_image_of_mem _ hx⟩
      exact Set.mem_iUnion.mpr ⟨i, QuotientGroup.eq.mp (he i)⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le ν W).trans_eq ?_)
    simp [W, measure_preimage_mul, mul_comm]
  refine (mul_le_mul_left hv _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  refine ProductLeviNecessity.card_mul_le_lintegral (Subgroup.center G) μ
    (fun i => g * j (r i)) K.isOpen ?_ f b (fun i => hf _ (hr i))
  intro i l hil
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ ⟨_, ⟨k', hk', rfl⟩, h⟩
  apply hil
  apply Subtype.ext
  rw [← he, ← he, QuotientGroup.eq]
  refine hker _ (k * k'⁻¹) (K.mul_mem hk (K.inv_mem hk')) ?_
  simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h ⊢
  rw [mul_assoc, mul_assoc] at h
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  exact mul_left_cancel h

end Packing

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)

abbrev data (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
  LocalFieldData.ofInstances F

abbrev inc (F : Type) [Field F] : B.unipotentRadical F →* GeneralLinear n F :=
  (B.parabolic F).subtype.comp (B.unipotentRadical F).subtype

/-- All unipotent lifts of the image of `K` lie in the compact projection of `K ∩ P`. -/
theorem compact_lifts (K : OpenSubgroup (GeneralLinear n F))
    (hK : IsCompact (K : Set (GeneralLinear n F))) :
    ∃ H : Subgroup (B.unipotentRadical F), IsOpen (H : Set (B.unipotentRadical F)) ∧ IsCompact (H : Set (B.unipotentRadical F)) ∧
      ∀ x, ∀ k ∈ K, (inc B F x : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) = k →
        x ∈ H := by
  let q := QuotientGroup.mk' (Subgroup.center (GeneralLinear n F))
  let H := (K.toSubgroup.map q).comap (q.comp (inc B F))
  have ho : IsOpen (H : Set (B.unipotentRadical F)) := (QuotientGroup.isOpenMap_coe _ K.isOpen).preimage
    (QuotientGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_subtype_val))
  refine ⟨H, ho, ?_, fun _ k hk h => ⟨k, hk, h.symm⟩⟩
  have hc := (B.isClosed_parabolic F).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hp : Continuous (B.unipotentPart F) :=
    continuous_fst.comp (B.decompositionHomeomorph F).continuous
  refine (hc.image hp).of_isClosed_subset (Subgroup.isClosed_of_isOpen H ho) ?_
  rintro x ⟨k, hk, h⟩
  have hz : (inc B F x)⁻¹ * k ∈ Subgroup.center (GeneralLinear n F) :=
    QuotientGroup.eq.mp h.symm
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨a, ha⟩ := hz
  let m := fun i : Fin B.length => GeneralLinear.scalar (n := B.size i) a
  refine ⟨x.val * B.leviInParabolic F m, ?_, congrArg Prod.fst ((B.decomposition F).apply_symm_apply (x,m))⟩
  change inc B F x * B.leviEmbedding F m ∈ K
  rw [show B.leviEmbedding F m = _ from B.leviEmbedding_diagonalScalar F a, ha,
    mul_inv_cancel_left]
  exact hk

private theorem continuous_action (z : B.Levi F) : Continuous (B.leviAction F z) := by
  change Continuous (fun x : B.unipotentRadical F => B.leviAction F z x)
  have h := (B.continuous_leviAction F).comp (continuous_const (y := z) |>.prodMk (continuous_id (X := B.unipotentRadical F)))
  simp only [Function.comp_def, id_eq] at h
  exact h

private theorem volume [ms : MeasurableSpace (B.unipotentRadical F)] [bs : BorelSpace (B.unipotentRadical F)]
    (ν : Measure (B.unipotentRadical F)) [hν : ν.IsHaarMeasure]
    (L : Set (B.unipotentRadical F)) (ho : IsOpen L) (m : B.Levi F) (t : ℕ) :
    ν ((B.leviAction F (m ^ t)) ⁻¹' L) = (↑(((data F).leviModulus B m : ℝ≥0)⁻¹) : ℝ≥0∞) ^ t * ν L := by
  have he : ν.map (B.leviAction F (m ^ t)) = (((data F).leviModulus B (m ^ t) : ℝ≥0)⁻¹) • ν :=
    @AllFieldBZ.glBlockModulusHaar (AllFieldBZ.LocalFieldPackage.ofField F) (data F) n B ms bs ν hν (m ^ t)
  have hcont : Continuous (B.leviAction F (m ^ t)) :=
    continuous_action B (m ^ t)
  rw [← Measure.map_apply hcont.measurable ho.measurableSet, he, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  erw [map_pow ((data F).leviModulus B) m, Units.val_pow_eq_pow_val, ← inv_pow, ENNReal.coe_pow]
  rfl

set_option maxHeartbeats 350000 in
private theorem expansion (K : OpenSubgroup (GeneralLinear n F))
    [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
    (ν : Measure (B.unipotentRadical F)) [ν.IsHaarMeasure]
    (L : Set (B.unipotentRadical F)) (hc : IsCompact L) (ho : IsOpen L)
    (hL : ∀ x ∈ L, inc B F x ∈ K) (m : B.Levi F) (t : ℕ) :
    ∃ A : Set (B.unipotentRadical F), IsCompact A ∧
      ν A = (↑(((data F).leviModulus B m : ℝ≥0)⁻¹) : ℝ≥0∞) ^ t * ν L ∧
      ∀ x ∈ A, ∃ u ∈ K, u * B.leviEmbedding F m ^ t = B.leviEmbedding F m ^ t * inc B F x := by
  let α := B.leviAction F (m ^ t)
  have hcont (z : B.Levi F) : Continuous (B.leviAction F z) :=
    continuous_action B z
  have hA : IsCompact (α ⁻¹' L) := by
    rw [show α ⁻¹' L = (B.leviAction F (m ^ t)⁻¹) '' L by
      rw [map_inv]; exact (Equiv.image_symm_eq_preimage α.toEquiv L).symm]
    exact hc.image (hcont _)
  have hvol := volume B ν L ho m t
  refine ⟨_, hA, hvol, fun x hx => ⟨_, hL _ hx, ?_⟩⟩
  rw [← map_pow (B.leviEmbedding F)]
  change B.leviEmbedding F (m ^ t) * inc B F x * (B.leviEmbedding F (m ^ t))⁻¹ * B.leviEmbedding F (m ^ t) = _
  rw [inv_mul_cancel_right]

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- For each power, the conjugation modulus measures the expanded set of
unipotent parameters. The constants are independent of the power. -/
theorem lower_bound (K : OpenSubgroup (GeneralLinear n F))
    (hK : IsCompact (K : Set (GeneralLinear n F)))
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (μ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) [μ.IsHaarMeasure]
    (m : B.Levi F) :
    ∃ C D : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ D < ∞ ∧
      ∀ (t : ℕ) (f : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) → ℝ≥0∞)
        (b : ℝ≥0∞),
        (∀ u ∈ K, ∀ k ∈ K, b ≤ f (QuotientGroup.mk (u * B.leviEmbedding F m ^ t * k))) →
        (↑(((data F).leviModulus B m : ℝ≥0)⁻¹) : ℝ≥0∞) ^ t * C * b ≤ D * ∫⁻ q, f q ∂μ := by
  let U := B.unipotentRadical F
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have : LocallyCompactSpace (GeneralLinear n F) := (data F).generalLinearLocallyCompactSpace n
  have : LocallyCompactSpace U := B.unipotentRadicalLocallyCompactSpace F
  let ν : Measure U := Measure.haar
  let L : Set U := (inc B F) ⁻¹' (K : Set (GeneralLinear n F))
  have hc : IsCompact L := (B.isClosed_unipotentRadical F).isClosedEmbedding_subtypeVal.isCompact_preimage
    ((B.isClosed_parabolic F).isClosedEmbedding_subtypeVal.isCompact_preimage hK)
  have ho : IsOpen L := K.isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hv : 0 < ν L := ho.measure_pos ν ⟨1, K.one_mem⟩
  let s :
    Set (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) := QuotientGroup.mk '' (K : Set (GeneralLinear n F))
  have hs : 0 < μ s := (QuotientGroup.isOpenMap_coe _ K.isOpen).measure_pos μ
    ⟨_, Set.mem_image_of_mem _ K.one_mem⟩
  have hs' : μ s < ∞ := (hK.image QuotientGroup.continuous_mk).measure_lt_top
  obtain ⟨H, hH, hcH, hker⟩ := compact_lifts B K hK
  refine ⟨ν L * μ s, ν (H : Set U), ENNReal.mul_pos hv.ne' hs.ne',
    ENNReal.mul_lt_top hc.measure_lt_top hs', hcH.measure_lt_top, ?_⟩
  intro t f b hf
  obtain ⟨A, hA, hvol, hmul⟩ := expansion B K ν L hc ho (fun _ hx => hx) m t
  refine le_trans (le_of_eq ?_) (packing (inc B F) K H hH hker ν μ (B.leviEmbedding F m ^ t) A hA f b ?_)
  · rw [hvol]; ac_rfl
  intro x hx k hk
  obtain ⟨u, hu, he⟩ := hmul x hx
  rw [← he]
  exact hf u hu k hk

open Filter Topology

/-- The limit at exponent two removes precisely the square of the half modulus. -/
private theorem remove_modulus (δ w : ℝ) (hd : 0 < δ) (hw : 0 < w)
    (h : ∀ ε : ℝ, 0 < ε → δ⁻¹ * (Real.sqrt δ * w) ^ (2 + ε) ≤ 1) : w ≤ 1 := by
  have ht : Continuous (fun ε : ℝ => δ⁻¹ * (Real.sqrt δ * w) ^ (2 + ε)) :=
    continuous_const.mul ((Real.continuous_const_rpow (by positivity : Real.sqrt δ * w ≠ 0)).comp
      (continuous_const.add continuous_id))
  have he := le_of_tendsto (ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    (eventually_mem_nhdsWithin.mono (fun ε hε => h ε hε))
  rw [add_zero, Real.rpow_two, mul_pow, Real.sq_sqrt hd.le, inv_mul_cancel_left₀ hd.ne'] at he
  nlinarith

/-- A nonzero geometric matrix coefficient on the compact double cosets of
the powers of a Levi element forces the normalized growth factor to be at most one. -/
theorem coefficient_bound
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (μ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) [μ.IsHaarMeasure]
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n F) V)
    (hπ : IsTemperedModCenter π μ) (K : OpenSubgroup (GeneralLinear n F))
    (hK : IsCompact (K : Set (GeneralLinear n F))) (m : B.Levi F)
    (ℓ : SmoothDual π) (x : V) (w d : ℝ) (hw : 0 < w) (hd : 0 < d)
    (hcoef : ∀ t : ℕ, ∀ u ∈ K, ∀ k ∈ K,
      ‖matrixCoefficient π ℓ x (u * B.leviEmbedding F m ^ t * k)‖ =
        (Real.sqrt ((data F).leviModulus B m : ℝ≥0) * w) ^ t * d) : w ≤ 1 := by
  obtain ⟨-, χ, hLp⟩ := hπ
  let δ : ℝ := ((data F).leviModulus B m : ℝ≥0)
  have hδ : 0 < δ := NNReal.coe_pos.mpr (Units.zero_lt _)
  let c := Real.sqrt δ * w
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr hδ) hw
  refine remove_modulus δ w hδ hw ?_
  intro ε hε
  have hr : 0 < 2 + ε := by linarith
  let f : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) → ℝ≥0∞ :=
    fun z => ‖χ.coefficientNorm ℓ x z‖ₑ ^ (2 + ε)
  have hI : ∫⁻ z, f z ∂μ < ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by simpa using hr) ENNReal.ofReal_ne_top (hLp ℓ x ε hε).eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hr.le] at h
  obtain ⟨C, D, hC, hC', hD, hlow⟩ := lower_bound B K hK μ m
  refine ProductLeviNecessity.le_one_of_forall_pow_mul_le
    (C0 := C.toReal * d ^ (2 + ε)) (I := (D * ∫⁻ z, f z ∂μ).toReal)
    (mul_pos (ENNReal.toReal_pos hC.ne' hC'.ne) (Real.rpow_pos_of_pos hd _)) ?_
  intro t
  have hh := hlow t f (ENNReal.ofReal (c ^ t * d) ^ (2 + ε)) (by
    intro u hu k hk
    unfold f
    rw [UnitaryCentralCharacter.coefficientNorm_mk, enorm_norm, ← ofReal_norm, hcoef t u hu k hk])
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hD hI).ne hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    NNReal.coe_inv, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    Real.mul_rpow (by positivity) hd.le, ← Real.rpow_pow_comm hc.le] at h
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) h
  unfold c δ
  ac_rfl

end Langlands.Classification.TemperedProduct
