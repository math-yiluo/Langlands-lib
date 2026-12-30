import Langlands.Endoscopy.LieKernel.CartanSaturationFinite
import Langlands.Endoscopy.LieKernel.CartanSaturationTransverse

/-! # Transport of regular patches into a centralizer -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.CartanSaturation.Descent

open LieAlgebra Weighted Langlands.Algebra Filter MeasureTheory Set
open scoped _root_.Topology NNReal ENNReal

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
  {T : Submodule F L} {H : LieSubalgebra F L}

private theorem ker_transport (a : L ≃ₗ⁅F⁆ L) {y : L} (hy : (ad F L y).ker = T)
    (x : L) : ⁅a y, x⁆ = 0 ↔ a.symm x ∈ T := by
  rw [← hy, LinearMap.mem_ker, ad_apply]
  have he : a ⁅y, a.symm x⁆ = ⁅a y, x⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
  rw [← he]
  exact ⟨fun h => a.injective (h.trans (map_zero a).symm), fun h => by rw [h, map_zero]⟩

private theorem transported_space (hT : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0)
    (a : L ≃ₗ⁅F⁆ L) (ha : ∀ t ∈ T, a t ∈ H) :
    ∃ (S : Submodule F H) (f : T ≃ₗ[F] S),
      (∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) ∧ ∀ t : T, ((f t).val : L) = a t.val := by
  let i : T →ₗ[F] H := (a.toLinearEquiv.toLinearMap.comp T.subtype).codRestrict
    H.toSubmodule (fun t => ha _ t.2)
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  refine ⟨i.range, LinearEquiv.ofInjective i hi, ?_, fun _ => rfl⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  apply Subtype.ext
  change ⁅a x.val, a y.val⁆ = 0
  rw [← LieEquiv.map_lie, hT x.val x.2 y.val y.2, map_zero]

private theorem transported_kernel (a : L ≃ₗ⁅F⁆ L) {S : Submodule F H}
    (f : T ≃ₗ[F] S) (hf : ∀ t : T, ((f t).val : L) = a t.val)
    {y : T} (hy : (ad F L y.val).ker = T) : (ad F H (f y).val).ker = S := by
  ext x
  have he : x ∈ (ad F H (f y).val).ker ↔ ⁅a y.val, x.val⁆ = 0 := by
    rw [← hf]
    exact ⟨fun h => congrArg Subtype.val (LinearMap.mem_ker.mp h),
      fun h => LinearMap.mem_ker.mpr (Subtype.ext h)⟩
  rw [he, ker_transport a hy]
  constructor
  · intro hx
    have h : (f ⟨a.symm x.val, hx⟩).val = x := Subtype.ext
      ((hf _).trans (a.apply_symm_apply x.val))
    exact h ▸ (f ⟨a.symm x.val, hx⟩).property
  · intro hx
    obtain ⟨v, hv⟩ := f.surjective ⟨x, hx⟩
    have hxv : x.val = a v.val := by simpa only [hv] using hf v
    rw [hxv, LieEquiv.symm_apply_apply]
    exact v.2

/-- The part obtained using one fixed map into the slice, followed by a
centre-fixing automorphism of the slice extending to the ambient Lie algebra. -/
private def piece (H : LieSubalgebra F L) (a : L ≃ₗ⁅F⁆ L) (B : Set T) : Set H :=
  {w | ∃ t ∈ B, ∃ v : H, a t.val = v.val ∧ ∃ b : H ≃ₗ⁅F⁆ H,
    (∀ c ∈ center F H, b c = c) ∧ (∃ g : L ≃ₗ⁅F⁆ L, ∀ x : H, (b x : L) = g x.val) ∧ b v = w}

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace L] [IsModuleTopology F L]
  [MeasurableSpace L] [BorelSpace L]

section Single

variable [TopologicalSpace H] [IsModuleTopology F H] [MeasurableSpace H] [BorelSpace H]

/-- Restrict a transferred regular parameter patch to the points which can be
moved into an open part of the slice. The restriction has constant discriminant
in the smaller algebra, even if the original transferred patch does not. -/
private theorem single (hT : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0)
    (ν : Measure T) [ν.IsAddHaarMeasure] (σ : Measure H) {U : Set H} (ho : IsOpen U)
    {d : ℝ} (hd : 0 < d) (hdisc : ∀ w ∈ U,
      lieDiscriminantFactor F (w : L) = lieDiscriminantFactor F w * d)
    (ih : ∀ (S : Submodule F H), (∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) →
      ∀ (τ : Measure S) [τ.IsAddHaarMeasure], Bound S σ τ U)
    (a : L ≃ₗ⁅F⁆ L) (ha : ∀ t ∈ T, a t ∈ H) :
    ∃ C : ℝ≥0, ∀ (B : Set T) (δ : ℝ), Regular T B δ →
      σ (U ∩ piece H a B) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal δ * ν B := by
  obtain ⟨S, f, hS, hf⟩ := transported_space hT a ha
  have := IsModuleTopology.isTopologicalAddGroup F T
  have := IsModuleTopology.isTopologicalAddGroup F H
  have := IsModuleTopology.toContinuousSMul F H
  have := IsModuleTopology.toContinuousSMul F T
  let e : T ≃L[F] S := { f with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap f.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap f.symm.toLinearMap }
  have := e.isAddHaarMeasure_map ν
  obtain ⟨C, hC⟩ := ih S hS (ν.map e)
  refine ⟨C * (d⁻¹).toNNReal, fun B δ hB => ?_⟩
  let V := {u : S | e.symm u ∈ B ∧ ∃ b : H ≃ₗ⁅F⁆ H,
    (∃ g : L ≃ₗ⁅F⁆ L, ∀ x : H, (b x : L) = g x.val) ∧ b u.val ∈ U}
  have hv : IsOpen V := by
    refine (hB.1.preimage e.symm.continuous).inter ?_
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨b, hbg, hb⟩
    have hc : Continuous fun x : S => b x.val :=
      (IsModuleTopology.continuous_of_linearMap b.toLinearEquiv.toLinearMap).comp continuous_subtype_val
    filter_upwards [(ho.preimage hc).mem_nhds hb] with x hx using ⟨b, hbg, hx⟩
  have hreg : Regular S V (δ / d) := by
    refine ⟨hv, div_pos hB.2.1 hd, ?_⟩
    intro u hu
    obtain ⟨t, rfl⟩ := e.surjective u
    obtain ⟨ht, b, ⟨g, hg⟩, hb⟩ := hu
    rw [e.symm_apply_apply] at ht
    obtain ⟨hk, hh⟩ := hB.2.2 t ht
    refine ⟨transported_kernel a f hf hk, (eq_div_iff hd.ne').mpr ?_⟩
    have hb' := hdisc _ hb
    have heq : lieDiscriminantFactor F (b (e t).val) = lieDiscriminantFactor F (e t).val := by
      unfold lieDiscriminantFactor
      rw [LeviDiscriminant.lieDiscriminant_lieEquiv]
    rw [heq] at hb'
    rw [← hb']
    have he : ((e t).val : L) = a t.val := hf t
    rw [hg, he, ← hh]
    unfold lieDiscriminantFactor
    rw [LeviDiscriminant.lieDiscriminant_lieEquiv, LeviDiscriminant.lieDiscriminant_lieEquiv]
  have hν : (ν.map e) V ≤ ν B := by
    rw [Measure.map_apply e.continuous.measurable hv.measurableSet]
    exact measure_mono fun t ht => by simpa using ht.1
  refine (measure_mono ?_).trans ((hC V (δ / d) hreg).trans ?_)
  · rintro w ⟨hw, t, ht, v, heq, b, hfix, hbg, hb⟩
    have htv : (e t).val = v := Subtype.ext ((hf t).trans heq)
    refine ⟨hw, v, ⟨e t, ⟨by simpa using ht, b, hbg, by rwa [htv, hb]⟩, htv⟩, b, hfix, hb⟩
  · rw [div_eq_mul_inv, ENNReal.ofReal_mul hB.2.1.le, ENNReal.coe_mul,
      show ((d⁻¹).toNNReal : ℝ≥0∞) = ENNReal.ofReal d⁻¹ from rfl]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_right hν ((C : ℝ≥0∞) * ENNReal.ofReal δ * ENNReal.ofReal d⁻¹)

/-- Sum the estimates for a finite collection of representatives. -/
private theorem sum_pieces (hT : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0)
    (ν : Measure T) [ν.IsAddHaarMeasure] (σ : Measure H) {U : Set H} (ho : IsOpen U)
    {d : ℝ} (hd : 0 < d) (hdisc : ∀ w ∈ U,
      lieDiscriminantFactor F (w : L) = lieDiscriminantFactor F w * d)
    (ih : ∀ (S : Submodule F H), (∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) →
      ∀ (τ : Measure S) [τ.IsAddHaarMeasure], Bound S σ τ U)
    (I : Finset (L ≃ₗ⁅F⁆ L)) (hI : ∀ a ∈ I, ∀ t ∈ T, a t ∈ H) :
    ∃ C : ℝ≥0, ∀ (B : Set T) (δ : ℝ), Regular T B δ →
      σ (U ∩ ⋃ a ∈ I, piece H a B) ≤ (C : ℝ≥0∞) * ENNReal.ofReal δ * ν B := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a I _ hi =>
    obtain ⟨C, hC⟩ := single hT ν σ ho hd hdisc ih a (hI a (Finset.mem_insert_self _ _))
    obtain ⟨C', hC'⟩ := hi fun b hb => hI b (Finset.mem_insert_of_mem hb)
    refine ⟨C + C', fun B δ hB => ?_⟩
    rw [ENNReal.coe_add, add_mul, add_mul, Finset.set_biUnion_insert, inter_union_distrib_left]
    exact (measure_union_le _ _).trans (add_le_add (hC _ _ hB) (hC' _ _ hB))

end Single

variable [FiniteDimensional F L] [IsKilling F L]

/-- An ambient saturation meets the slice only in the union of the transferred
pieces. The choice of representatives is independent of the regular patch. -/
theorem slice_bound (hT : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0)
    [TopologicalSpace H] [IsModuleTopology F H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure T) [ν.IsAddHaarMeasure] (σ : Measure H) {U : Set H} (ho : IsOpen U)
    {d : ℝ} (hd : 0 < d) (hu : ∀ w ∈ U, (∀ x : L, ⁅(w : L), x⁆ = 0 → x ∈ H) ∧
      lieDiscriminantFactor F (w : L) = lieDiscriminantFactor F w * d)
    (hres : ∀ g : L ≃ₗ⁅F⁆ L, (∀ c ∈ center F H, g (c : L) = c) →
      ∃ b : H ≃ₗ⁅F⁆ H, (∀ c ∈ center F H, b c = c) ∧ ∀ v : H, (b v : L) = g (v : L))
    (ih : ∀ (S : Submodule F H), (∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) →
      ∀ (τ : Measure S) [τ.IsAddHaarMeasure], Bound S σ τ U) :
    ∃ C : ℝ≥0, ∀ (B : Set T) (δ : ℝ), Regular T B δ →
      σ {w ∈ U | (w : L) ∈ sat F (T.subtype '' B)} ≤ (C : ℝ≥0∞) * ENNReal.ofReal δ * ν B := by
  by_cases h : ∃ y : L, (ad F L y).ker = T ∧ lieDiscriminant F y ≠ 0
  · obtain ⟨y, hy, hd'⟩ := h
    obtain ⟨I, hI, hrep⟩ := finite_representatives hT hy hd' H
    obtain ⟨C, hC⟩ := sum_pieces hT ν σ ho hd (fun w hw => (hu w hw).2) ih I hI
    refine ⟨C, fun B δ hB => (measure_mono ?_).trans (hC B δ hB)⟩
    rintro w ⟨hw, _, ⟨t, ht, rfl⟩, e, -, he⟩
    change e t.val = w.val at he
    have heT (x : L) (hx : x ∈ T) : e x ∈ H := by
      apply (hu w hw).1
      rw [← he, ← LieEquiv.map_lie, hT _ t.2 _ hx, map_zero]
    have heZ (c : H) (hc : c ∈ center F H) : e.symm c.val ∈ T := by
      rw [← ker_transport e (hB.2.2 t ht).1, he]
      exact congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule F H H c).mp hc w)
    obtain ⟨a, ha, heq⟩ := hrep e heT heZ
    let g := a.symm.trans e
    have hfix (c : H) (hc : c ∈ center F H) : g c.val = c.val := by
      change e (a.symm c.val) = c.val
      rw [heq c hc, LieEquiv.apply_symm_apply]
    obtain ⟨b, hb, hbg⟩ := hres g hfix
    let v : H := ⟨a t.val, hI a ha _ t.2⟩
    refine ⟨hw, mem_iUnion₂.mpr ⟨a, ha, t, ht, v, rfl, b, hb, ⟨g, hbg⟩, Subtype.ext ?_⟩⟩
    rw [hbg]
    change e (a.symm (a t.val)) = _
    rw [LieEquiv.symm_apply_apply, he]
  · refine ⟨0, fun B δ hB => ?_⟩
    have he : B = ∅ := eq_empty_of_forall_notMem fun t ht => by
      obtain ⟨hk, hd'⟩ := hB.2.2 t ht
      apply h ⟨t.val, hk, ?_⟩
      intro hz
      rw [lieDiscriminantFactor, hz, map_zero, Real.sqrt_zero] at hd'
      exact hB.2.1.ne hd'
    simp [he, sat]

end Langlands.Endoscopy.LieKernel.CartanSaturation.Descent
