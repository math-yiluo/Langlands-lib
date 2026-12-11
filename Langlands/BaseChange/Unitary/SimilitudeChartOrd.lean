import Langlands.BaseChange.Unitary.SimilitudeLevelCenter
import Langlands.BaseChange.Unitary.SimilitudeChartTorus
import Langlands.BaseChange.CyclicAlgebraDeterminant

/-! # Orders of multipliers and of the common norm in the chart products

See `SimilitudeChartOrd.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- An element of a local field has order zero exactly when it and its inverse are integral. -/
theorem ord_eq_zero_iff_of_mul_eq_one {K : Type*} [Field K] (T : LocalFieldData K) {x y : K}
    (hxy : x * y = 1) : T.ord x = 0 ↔ x ∈ T.Integers ∧ y ∈ T.Integers := by
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  have hint (z : K) (hz : z ≠ 0) : z ∈ T.Integers ↔ 0 ≤ T.ord z := by
    rw [← T.normalizedAbs_le_one_iff_mem_integers, T.normalizedAbs_of_ne_zero hz,
      zpow_le_one_iff_right₀ hq, neg_nonpos]
  subst hy
  rw [hint x hx, hint x⁻¹ (inv_ne_zero hx), T.ord_inv, neg_nonneg]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

/-- A unit of a local field has order zero exactly when it and its inverse have compact
powers. -/
theorem ord_eq_zero_iff_hasCompactPowers {K : Type*} [Field K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] (x : Kˣ) :
    (LocalFieldData.ofInstances K).ord (x : K) = 0 ↔
      HasCompactPowers (x : K) ∧ HasCompactPowers ((x⁻¹ : Kˣ) : K) := by
  rw [ord_eq_zero_iff_of_mul_eq_one _ x.mul_inv]
  exact and_congr (HasCompactPowers.iff_mem_integers _ _).symm
    (HasCompactPowers.iff_mem_integers _ _).symm

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F)

/-- Every component of `x` has order `k`. -/
def HasConstantOrd (x : E.L) (k : ℤ) : Prop :=
  ∀ j, (E.localData j).ord (x j) = k

/-- The component fields are unramified: a base scalar keeps its order. -/
theorem ord_algebraMap (j : E.I) (x : F) :
    (E.localData j).ord (algebraMap F (E.B j) x) = (LocalFieldData.ofInstances F).ord x := by
  simp only [LocalFieldData.ord, E.unramified]

theorem units_apply_ne_zero (x : E.Lˣ) (j : E.I) : (x : E.L) j ≠ 0 :=
  (x.isUnit.map (Pi.evalRingHom E.B j)).ne_zero

theorem ord_units_mul_apply (x y : E.Lˣ) (j : E.I) :
    (E.localData j).ord (((x * y : E.Lˣ) : E.L) j) =
      (E.localData j).ord ((x : E.L) j) + (E.localData j).ord ((y : E.L) j) := by
  rw [Units.val_mul, Pi.mul_apply, LocalFieldData.ord_mul _ (E.units_apply_ne_zero x j)
    (E.units_apply_ne_zero y j)]

theorem ord_units_inv_apply (x : E.Lˣ) (j : E.I) :
    (E.localData j).ord (((x⁻¹ : E.Lˣ) : E.L) j) = -(E.localData j).ord ((x : E.L) j) := by
  have h : ((x⁻¹ : E.Lˣ) : E.L) j * (x : E.L) j = 1 := congrFun x.inv_mul j
  rw [eq_inv_of_mul_eq_one_left h, LocalFieldData.ord_inv]

/-- A unit of the coefficient algebra has order zero in every component exactly when it and
its inverse have compact powers. -/
theorem ord_eq_zero_iff_hasCompactPowers (x : E.Lˣ) :
    E.HasConstantOrd x 0 ↔
      HasCompactPowers (x : E.L) ∧ HasCompactPowers ((x⁻¹ : E.Lˣ) : E.L) := by
  rw [E.hasCompactPowers_iff, E.hasCompactPowers_iff]
  have h (j : E.I) := ord_eq_zero_iff_of_mul_eq_one (E.localData j)
    (congrFun x.mul_inv j : (x : E.L) j * ((x⁻¹ : E.Lˣ) : E.L) j = 1)
  constructor
  · intro hx
    exact ⟨fun j => ((h j).mp (hx j)).1, fun j => ((h j).mp (hx j)).2⟩
  · rintro ⟨h1, h2⟩ j
    exact (h j).mpr ⟨h1 j, h2 j⟩

/-- An automorphism over the base field preserves units of order zero in every component. -/
theorem hasConstantOrd_zero_algEquiv (σ : E.L ≃ₐ[F] E.L) (x : E.Lˣ)
    (hx : E.HasConstantOrd x 0) : E.HasConstantOrd (σ x) 0 := by
  obtain ⟨h1, h2⟩ := (E.ord_eq_zero_iff_hasCompactPowers x).mp hx
  exact (E.ord_eq_zero_iff_hasCompactPowers (Units.map σ.toMonoidHom x)).mpr
    ⟨h1.map σ.toMonoidHom (E.continuous_algEquiv σ),
      h2.map σ.toMonoidHom (E.continuous_algEquiv σ)⟩

/-- An automorphism over the base field preserves units of a constant order. -/
theorem hasConstantOrd_algEquiv (σ : E.L ≃ₐ[F] E.L) (x : E.Lˣ) {k : ℤ}
    (hx : E.HasConstantOrd x k) : E.HasConstantOrd (σ x) k := by
  obtain ⟨c, hc0, hck⟩ := (LocalFieldData.ofInstances F).ord_surjective_nonzero k
  let a : E.Lˣ := Units.map (algebraMap F E.L).toMonoidHom (Units.mk0 c hc0)
  have ha (j : E.I) : (E.localData j).ord ((a : E.L) j) = k := by
    change (E.localData j).ord (algebraMap F (E.B j) c) = k
    rw [E.ord_algebraMap, hck]
  have hy : E.HasConstantOrd (x * a⁻¹ : E.Lˣ) 0 := by
    intro j
    rw [E.ord_units_mul_apply, E.ord_units_inv_apply, hx j, ha j, add_neg_cancel]
  have hσy := E.hasConstantOrd_zero_algEquiv σ _ hy
  have hσa : σ (a : E.L) = a := σ.commutes c
  intro j
  have hxa : (x : E.L) = ((x * a⁻¹ : E.Lˣ) : E.L) * (a : E.L) := by
    rw [← Units.val_mul, inv_mul_cancel_right]
  have hσ : σ (x : E.L) = (Units.map σ.toMonoidHom (x * a⁻¹) : E.L) * (a : E.L) := by
    rw [hxa, map_mul, hσa]
    rfl
  have hσ' : σ (x : E.L) = ((Units.map σ.toMonoidHom (x * a⁻¹) * a : E.Lˣ) : E.L) := by
    rw [Units.val_mul, ← hσ]
  rw [hσ', E.ord_units_mul_apply, ha j]
  have h0 := hσy j
  change (E.localData j).ord (((Units.map σ.toMonoidHom (x * a⁻¹) : E.Lˣ) : E.L) j) = 0 at h0
  rw [h0, zero_add]

end UnramifiedEtaleCoordinates

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The scalar embedding is a closed embedding, so it preserves and reflects compact powers. -/
theorem hasCompactPowers_scalar_iff (x : S) :
    HasCompactPowers (C.scalar x) ↔ HasCompactPowers x := by
  constructor
  · rintro ⟨K, hK, hx⟩
    exact ⟨C.scalar ⁻¹' K, C.scalar_closedEmbedding.isCompact_preimage hK,
      fun k => by simpa only [Set.mem_preimage, map_pow] using hx k⟩
  · intro hx
    exact hx.map C.scalar.toMonoidHom C.scalar_closedEmbedding.continuous

/-- A scalar unit has valuation one at every index exactly when it and its inverse have
compact powers. -/
theorem valuation_scalar_eq_one_iff (t : Sˣ) :
    (∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar t w) = 1) ↔
      HasCompactPowers (t : S) ∧ HasCompactPowers ((t⁻¹ : Sˣ) : S) := by
  rw [← C.hasCompactPowers_scalar_iff, ← C.hasCompactPowers_scalar_iff, C.hasCompactPowers_iff,
    C.hasCompactPowers_iff]
  have hmul (w : C.unitary.W) : C.scalar (t : S) w * C.scalar ((t⁻¹ : Sˣ) : S) w = 1 := by
    rw [← Pi.mul_apply, ← map_mul, Units.mul_inv, map_one, Pi.one_apply]
  constructor
  · intro h
    refine ⟨fun w => (Valuation.mem_integer_iff _ _).mpr (h w).le,
      fun w => (Valuation.mem_integer_iff _ _).mpr ?_⟩
    have h' := congrArg (ValuativeRel.valuation (C.unitary.B w)) (hmul w)
    rw [map_mul, h w, one_mul, map_one] at h'
    exact h'.le
  · rintro ⟨h1, h2⟩ w
    exact valuation_eq_one_of_mul_eq_one (hmul w) ((Valuation.mem_integer_iff _ _).mp (h1 w))
      ((Valuation.mem_integer_iff _ _).mp (h2 w))

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

theorem valuation_base_scalar_eq_one_iff (t : Fˣ) :
    (∀ w, ValuativeRel.valuation (D.base.unitary.B w) (D.base.scalar t w) = 1) ↔
      (LocalFieldData.ofInstances F).ord (t : F) = 0 :=
  (D.base.valuation_scalar_eq_one_iff t).trans (ord_eq_zero_iff_hasCompactPowers t).symm

theorem valuation_upper_scalar_eq_one_iff (t : D.extension.Lˣ) :
    (∀ w, ValuativeRel.valuation (D.upper.unitary.B w) (D.upper.scalar t w) = 1) ↔
      D.extension.HasConstantOrd t 0 :=
  (D.upper.valuation_scalar_eq_one_iff t).trans
    (D.extension.ord_eq_zero_iff_hasCompactPowers t).symm

end UnramifiedSimilitudeDatum

section Chart

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

/-- The common norm of a unit of constant order `k` has order `degree * k`. -/
theorem ord_commonNorm (s : D.extension.Lˣ) (k : ℤ)
    (hs : ∀ j, (D.extension.localData j).ord (s.val j) = k) :
    (LocalFieldData.ofInstances F₀).ord (D.commonNorm s).val = (D.degree : ℤ) * k := by
  obtain ⟨j⟩ : Nonempty D.extension.I := inferInstance
  have hN : algebraMap F₀ D.extension.L (D.commonNorm s).val =
      ∏ i ∈ Finset.range D.degree, (D.generator ^ i) s.val :=
    (D.cyclic.prod_powers_eq_algebraMap_norm s.val).symm
  rw [← D.extension.ord_algebraMap j,
    show algebraMap F₀ (D.extension.B j) (D.commonNorm s).val =
      algebraMap F₀ D.extension.L (D.commonNorm s).val j from rfl, hN, Finset.prod_apply]
  have hσ (i : ℕ) : (D.extension.localData j).ord (((D.generator ^ i) s.val) j) = k :=
    D.extension.hasConstantOrd_algEquiv (D.generator ^ i) s hs j
  have hne (i : ℕ) : ((D.generator ^ i) s.val) j ≠ 0 :=
    D.extension.units_apply_ne_zero (Units.map (D.generator ^ i).toMonoidHom s) j
  have key (m : ℕ) : (∏ i ∈ Finset.range m, ((D.generator ^ i) s.val) j) ≠ 0 ∧
      (D.extension.localData j).ord (∏ i ∈ Finset.range m, ((D.generator ^ i) s.val) j) =
        (m : ℤ) * k := by
    induction m with
    | zero => simp [LocalFieldData.ord_one]
    | succ m ih =>
      rw [Finset.prod_range_succ]
      refine ⟨mul_ne_zero ih.1 (hne m), ?_⟩
      rw [LocalFieldData.ord_mul _ ih.1 (hne m), ih.2, hσ m]
      push_cast
      ring
  exact (key D.degree).2

variable [NeZero n]

/-- On the ordinary side, the multiplier orders of a torus point are those of the chart
exactly when the point has the Cartan cocharacter of a chart torus point. -/
theorem multiplierOrd₀_mem_iff (c : ChartMultiplierConstraint) (t : D.T₀) :
    D.multiplierOrd₀ (D.ν₀ (D.torusι₀ t)) ∈ D.multiplierOrd₀ '' (D.C₀ c : Set D.A₀) ↔
      ∃ t' : D.T₀, D.torusι₀ t' ∈ D.J₀ c ∧ D.cartanOrd₀ t' = D.cartanOrd₀ t := by
  have hmul (i : I) (x y : (F i)ˣ) : (LocalFieldData.ofInstances (F i)).ord ((x * y : (F i)ˣ) : F i) =
      (LocalFieldData.ofInstances (F i)).ord (x : F i) +
        (LocalFieldData.ofInstances (F i)).ord (y : F i) := by
    rw [Units.val_mul, LocalFieldData.ord_mul _ x.ne_zero y.ne_zero]
  have hinv (i : I) (x : (F i)ˣ) : (LocalFieldData.ofInstances (F i)).ord ((x⁻¹ : (F i)ˣ) : F i) =
      -(LocalFieldData.ofInstances (F i)).ord (x : F i) := by
    rw [Units.val_inv_eq_inv_val, LocalFieldData.ord_inv]
  constructor
  · rintro ⟨s, hs, hord⟩
    have hu (i : I) : ∀ w, ValuativeRel.valuation ((D.relative i).base.unitary.B w)
        ((D.relative i).base.scalar (((D.ν₀ (D.torusι₀ t) i)⁻¹ * s i : (F i)ˣ) : F i) w) = 1 := by
      rw [(D.relative i).valuation_base_scalar_eq_one_iff, hmul, hinv]
      have h := congrFun hord i
      simp only [multiplierOrd₀] at h
      rw [h, neg_add_cancel]
    choose z hzK hzT hzc hzν using fun i =>
      (D.relative i).base.exists_central_of_valuation_eq_one _ (hu i)
    refine ⟨t * fun i => ⟨z i, hzT i⟩, ?_, ?_⟩
    · have he : D.ν₀ (D.torusι₀ (t * fun i => ⟨z i, hzT i⟩)) = s := by
        funext i
        change (D.relative i).base.multiplier ((t i).val * z i) = s i
        rw [map_mul, hzν i]
        exact mul_inv_cancel_left _ _
      change D.ν₀ (D.torusι₀ _) ∈ D.C₀ c
      rw [he]
      exact hs
    · funext i
      change (D.relative i).base.diagonalOrd (t i * ⟨z i, hzT i⟩) =
        (D.relative i).base.diagonalOrd (t i)
      rw [SimilitudeModel.diagonalOrd_mul,
        ((D.relative i).base.mem_K_iff_diagonalOrd_eq_zero ⟨z i, hzT i⟩).mp (hzK i), add_zero]
  · rintro ⟨t', ht', hc⟩
    refine ⟨D.ν₀ (D.torusι₀ t'), ht', ?_⟩
    funext i
    have hk : ((t' i)⁻¹ * t i).val ∈ (D.relative i).base.K.subgroup := by
      rw [SimilitudeModel.mem_K_iff_diagonalOrd_eq_zero, SimilitudeModel.diagonalOrd_mul,
        SimilitudeModel.diagonalOrd_inv]
      have h : (D.relative i).base.diagonalOrd (t' i) = (D.relative i).base.diagonalOrd (t i) :=
        congrFun hc i
      rw [h, neg_add_cancel]
    have h0 := ((D.relative i).valuation_base_scalar_eq_one_iff _).mp
      ((D.relative i).base.valuation_scalar_multiplier_of_mem_K hk)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hmul, hinv] at h0
    change (LocalFieldData.ofInstances (F i)).ord ((D.relative i).base.multiplier (t' i).val : F i) =
      (LocalFieldData.ofInstances (F i)).ord ((D.relative i).base.multiplier (t i).val : F i)
    linarith

/-- On the extension side, the multiplier orders of a torus point are those of the chart
exactly when the point has the Cartan cocharacter of a chart torus point. -/
theorem multiplierOrdₑ_mem_iff (c : ChartMultiplierConstraint) (t : D.Tₑ) :
    D.multiplierOrdₑ (D.νₑ (D.torusιₑ t)) ∈ D.multiplierOrdₑ '' (D.Cₑ c : Set D.Aₑ) ↔
      ∃ t' : D.Tₑ, D.torusιₑ t' ∈ D.Jₑ c ∧ D.cartanOrdₑ t' = D.cartanOrdₑ t := by
  constructor
  · rintro ⟨s, hs, hord⟩
    have hu (i : I) : ∀ w, ValuativeRel.valuation ((D.relative i).upper.unitary.B w)
        ((D.relative i).upper.scalar
          (((D.νₑ (D.torusιₑ t) i)⁻¹ * s i : (D.relative i).extension.Lˣ) :
            (D.relative i).extension.L) w) = 1 := by
      rw [(D.relative i).valuation_upper_scalar_eq_one_iff]
      intro j
      rw [UnramifiedEtaleCoordinates.ord_units_mul_apply,
        UnramifiedEtaleCoordinates.ord_units_inv_apply]
      have h := congrFun (congrFun hord i) j
      simp only [multiplierOrdₑ] at h
      rw [h, neg_add_cancel]
    choose z hzK hzT hzc hzν using fun i =>
      (D.relative i).upper.exists_central_of_valuation_eq_one _ (hu i)
    refine ⟨t * fun i => ⟨z i, hzT i⟩, ?_, ?_⟩
    · have he : D.νₑ (D.torusιₑ (t * fun i => ⟨z i, hzT i⟩)) = s := by
        funext i
        change (D.relative i).upper.multiplier ((t i).val * z i) = s i
        rw [map_mul, hzν i]
        exact mul_inv_cancel_left _ _
      change D.νₑ (D.torusιₑ _) ∈ D.Cₑ c
      rw [he]
      exact hs
    · funext i
      change (D.relative i).upper.diagonalOrd (t i * ⟨z i, hzT i⟩) =
        (D.relative i).upper.diagonalOrd (t i)
      rw [SimilitudeModel.diagonalOrd_mul,
        ((D.relative i).upper.mem_K_iff_diagonalOrd_eq_zero ⟨z i, hzT i⟩).mp (hzK i), add_zero]
  · rintro ⟨t', ht', hc⟩
    refine ⟨D.νₑ (D.torusιₑ t'), ht', ?_⟩
    funext i j
    have hk : ((t' i)⁻¹ * t i).val ∈ (D.relative i).upper.K.subgroup := by
      rw [SimilitudeModel.mem_K_iff_diagonalOrd_eq_zero, SimilitudeModel.diagonalOrd_mul,
        SimilitudeModel.diagonalOrd_inv]
      have h : (D.relative i).upper.diagonalOrd (t' i) = (D.relative i).upper.diagonalOrd (t i) :=
        congrFun hc i
      rw [h, neg_add_cancel]
    have h0 := ((D.relative i).valuation_upper_scalar_eq_one_iff _).mp
      ((D.relative i).upper.valuation_scalar_multiplier_of_mem_K hk) j
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
      UnramifiedEtaleCoordinates.ord_units_mul_apply,
      UnramifiedEtaleCoordinates.ord_units_inv_apply] at h0
    change ((D.relative i).extension.localData j).ord
        (((D.relative i).upper.multiplier (t' i).val : (D.relative i).extension.L) j) =
      ((D.relative i).extension.localData j).ord
        (((D.relative i).upper.multiplier (t i).val : (D.relative i).extension.L) j)
    linarith

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
