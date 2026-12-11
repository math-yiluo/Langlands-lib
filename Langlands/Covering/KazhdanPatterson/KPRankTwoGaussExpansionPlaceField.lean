import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionShellIntegrals
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumWellDefinedStatement
import Langlands.Covering.KazhdanPatterson.KPFiniteSphericalFactor

/-! # The completion at a finite place as a nonarchimedean local field -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open NumberField IsDedekindDomain Langlands.Global ValuativeRel KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Global.HeckeFunctionalEquation

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] (v : Langlands.Global.FinitePlace K)

section Order

theorem norm_le_norm_iff_ord (x y : (HeightOneSpectrum.adicAbv K v).Completion) :
    ‖x‖ ≤ ‖y‖ ↔ FML.ord _ y ≤ FML.ord _ x := by
  rw [FML.ord_le_ord_iff, finitePlaceCompletion_vle_iff v]

theorem mem_integralRing_iff_ord (x : (HeightOneSpectrum.adicAbv K v).Completion) :
    x ∈ kpNumberFieldIntegralRings (K := K) (.inl v) ↔ 0 ≤ FML.ord _ x := by
  rw [mem_kpNumberFieldIntegralRings_iff_norm,
    ← norm_one (α := (HeightOneSpectrum.adicAbv K v).Completion), norm_le_norm_iff_ord, FML.ord_one]

theorem mem_integralRing_iff_mem_lattice (x : (HeightOneSpectrum.adicAbv K v).Completion) :
    x ∈ kpNumberFieldIntegralRings (K := K) (.inl v) ↔
      x ∈ FML.lattice (HeightOneSpectrum.adicAbv K v).Completion 0 := by
  rw [mem_integralRing_iff_ord, FML.mem_lattice]
  rfl

theorem norm_lt_one_iff_ord (x : (HeightOneSpectrum.adicAbv K v).Completion) :
    ‖x‖ < 1 ↔ 0 < FML.ord _ x := by
  rw [← norm_one (α := (HeightOneSpectrum.adicAbv K v).Completion), lt_iff_not_ge,
    norm_le_norm_iff_ord, FML.ord_one, lt_iff_not_ge]

theorem mem_units_iff_ord (x : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    x ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units ↔
      FML.ord _ (x : (HeightOneSpectrum.adicAbv K v).Completion) = 0 := by
  have hinv : FML.ord _ ((x⁻¹ : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
      (HeightOneSpectrum.adicAbv K v).Completion) =
      -FML.ord _ (x : (HeightOneSpectrum.adicAbv K v).Completion) := by
    rw [Units.val_inv_eq_inv_val, (FML.ord _).map_inv]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, FML.ord _ (x : (HeightOneSpectrum.adicAbv K v).Completion) =
      ((m : ℤ) : WithTop ℤ) := by
    have hne : FML.ord _ (x : (HeightOneSpectrum.adicAbv K v).Completion) ≠ ⊤ :=
      (FML.ord_ne_top_iff _).mpr x.ne_zero
    exact WithTop.ne_top_iff_exists.mp hne |>.imp fun a ha => ha.symm
  rw [hm] at hinv ⊢
  constructor
  · intro hx
    have h1 := (mem_integralRing_iff_ord v _).mp hx.1
    have h2 := (mem_integralRing_iff_ord v _).mp hx.2
    change 0 ≤ FML.ord _ (x : (HeightOneSpectrum.adicAbv K v).Completion) at h1
    change 0 ≤ FML.ord _ ((x⁻¹ : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
      (HeightOneSpectrum.adicAbv K v).Completion) at h2
    rw [hm] at h1
    rw [hinv] at h2
    have h1' : (0 : ℤ) ≤ m := WithTop.coe_le_coe.mp h1
    have h2' : (0 : ℤ) ≤ -m := WithTop.coe_le_coe.mp (by exact_mod_cast h2)
    change ((m : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ)
    rw [WithTop.coe_eq_coe]
    omega
  · intro h
    have hm0 : m = 0 := WithTop.coe_eq_coe.mp (by exact_mod_cast h)
    subst hm0
    refine ⟨(mem_integralRing_iff_ord v _).mpr ?_, (mem_integralRing_iff_ord v _).mpr ?_⟩
    · change _ ≤ FML.ord _ (x : (HeightOneSpectrum.adicAbv K v).Completion)
      rw [hm]
      exact le_refl _
    · change _ ≤ FML.ord _ ((x⁻¹ : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
        (HeightOneSpectrum.adicAbv K v).Completion)
      rw [hinv]
      simp

end Order

section Absolute

theorem residueCardinality_eq :
    LocalField.residueCardinality (HeightOneSpectrum.adicAbv K v).Completion =
      Ideal.absNorm v.asIdeal := by
  rw [LocalField.residueCardinality, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact finitePlaceCompletion_residueField_card v

/-- On the completion at a finite place the residue-normalized absolute value is the norm. -/
theorem residueAbs_eq_norm (x : (HeightOneSpectrum.adicAbv K v).Completion) :
    LocalField.residueNormalizedAbsoluteValue _ x = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    rw [(LocalField.residueNormalizedAbsoluteValue _).map_zero, norm_zero]
  · have h := congrArg (fun f => ((f (Units.mk0 x hx) : ℂˣ) : ℂ))
      (kpAbsoluteValueCharacter_finiteCompletion v)
    rw [kpAbsoluteValueCharacter_apply] at h
    change _ = ((HeckeCharacter.normPower K 1).finiteComponent v
      (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (Units.mk0 x hx)) : ℂ) at h
    rw [HeckeCharacter.normPower_finiteComponent, one_mul, ← Complex.ofReal_exp] at h
    have hpos : 0 < ‖finitePlaceCompletionRingEquiv v x‖ :=
      norm_pos_iff.mpr ((map_ne_zero _).mpr hx)
    change _ = ((Real.exp (Real.log ‖finitePlaceCompletionRingEquiv v x‖) : ℝ) : ℂ) at h
    rw [Real.exp_log hpos] at h
    have hmap : ‖finitePlaceCompletionRingEquiv v x‖ = ‖x‖ :=
      (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero (map_zero _) _
    rw [← hmap]
    exact_mod_cast h

theorem norm_of_ord_eq {x : (HeightOneSpectrum.adicAbv K v).Completion} {k : ℤ}
    (hx : FML.ord _ x = ((k : ℤ) : WithTop ℤ)) :
    ‖x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  rw [← residueAbs_eq_norm, LocalField.residueNormalizedAbsoluteValue_of_ord_eq _ hx,
    residueCardinality_eq]

theorem one_lt_absNorm : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
  rw [← residueCardinality_eq v]
  exact_mod_cast LocalField.residueCardinality_gt_one _

theorem ord_algebraMap {a : K} (ha : a ≠ 0) :
    FML.ord (HeightOneSpectrum.adicAbv K v).Completion
        (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a) =
      ((-WithZero.log (v.valuation K a) : ℤ) : WithTop ℤ) := by
  have h0 : algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a ≠ 0 :=
    (map_ne_zero _).mpr ha
  obtain ⟨k, hk⟩ : ∃ k : ℤ, FML.ord (HeightOneSpectrum.adicAbv K v).Completion
      (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a) = ((k : ℤ) : WithTop ℤ) := by
    have hne := (FML.ord_ne_top_iff (HeightOneSpectrum.adicAbv K v).Completion).mpr h0
    exact WithTop.ne_top_iff_exists.mp hne |>.imp fun a ha => ha.symm
  have hv0 : v.valuation K a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have h1 := norm_of_ord_eq v hk
  rw [norm_algebraMap_finitePlaceCompletion, HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ hv0, NNReal.coe_zpow, NNReal.coe_natCast] at h1
  have hq := one_lt_absNorm v
  have h2 := (zpow_right_inj₀ (zero_lt_one.trans hq) hq.ne').mp h1
  rw [hk, WithTop.coe_eq_coe]
  omega

theorem valuation_le_iff_ord {a : K} (k : ℤ) :
    v.valuation K a ≤ WithZero.exp (-k) ↔
      ((k : ℤ) : WithTop ℤ) ≤ FML.ord (HeightOneSpectrum.adicAbv K v).Completion
        (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [ord_algebraMap v ha, WithTop.coe_le_coe]
    have hv0 : v.valuation K a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
    rw [← WithZero.exp_log hv0, WithZero.exp_le_exp, WithZero.log_exp]
    omega

theorem valuation_eq_one_iff_ord {a : K} :
    v.valuation K a = 1 ↔
      FML.ord (HeightOneSpectrum.adicAbv K v).Completion
        (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a) = 0 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [ord_algebraMap v ha]
    have hv0 : v.valuation K a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
    constructor
    · intro h
      rw [h, WithZero.log_one, neg_zero]
      rfl
    · intro h
      have h' : -WithZero.log (v.valuation K a) = 0 := WithTop.coe_eq_coe.mp (by exact_mod_cast h)
      rw [← WithZero.exp_log hv0, show WithZero.log (v.valuation K a) = 0 by omega,
        WithZero.exp_zero]

end Absolute

section PlaceCompletion

/-- The valuative relation of the completion at a finite place, on `placeCompletion`. -/
@[reducible]
def placeValuativeRel (v : Langlands.Global.FinitePlace K) :
    ValuativeRel (placeCompletion K (.inl v)) :=
  finitePlaceLocalArtinCompletionValuativeRel v

/-- The completion at a finite place, as `placeCompletion`, is a nonarchimedean local field. -/
theorem placeIsNonarchimedeanLocalField (v : Langlands.Global.FinitePlace K) :
    @IsNonarchimedeanLocalField (placeCompletion K (.inl v)) _ (placeValuativeRel v) _ :=
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v

attribute [local instance] placeValuativeRel placeIsNonarchimedeanLocalField

theorem mem_integralRing_iff_ord' (x : placeCompletion K (.inl v)) :
    x ∈ kpNumberFieldIntegralRings (K := K) (.inl v) ↔
      0 ≤ FML.ord (placeCompletion K (.inl v)) x :=
  mem_integralRing_iff_ord v x

theorem mem_integralRing_iff_mem_lattice' (x : placeCompletion K (.inl v)) :
    x ∈ kpNumberFieldIntegralRings (K := K) (.inl v) ↔
      x ∈ FML.lattice (placeCompletion K (.inl v)) 0 :=
  mem_integralRing_iff_mem_lattice v x

theorem mem_units_iff_ord' (x : (placeCompletion K (.inl v))ˣ) :
    x ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units ↔
      FML.ord (placeCompletion K (.inl v)) (x : placeCompletion K (.inl v)) = 0 :=
  mem_units_iff_ord v x

theorem ord_algebraMap' {a : K} (ha : a ≠ 0) :
    FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) a) =
      ((-WithZero.log (v.valuation K a) : ℤ) : WithTop ℤ) :=
  ord_algebraMap v ha

theorem valuation_le_iff_ord' {a : K} (k : ℤ) :
    v.valuation K a ≤ WithZero.exp (-k) ↔
      ((k : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v))
        (algebraMap K (placeCompletion K (.inl v)) a) :=
  valuation_le_iff_ord v k

theorem valuation_eq_one_iff_ord' {a : K} :
    v.valuation K a = 1 ↔
      FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) a) = 0 :=
  valuation_eq_one_iff_ord v

end PlaceCompletion

section Character

/-- The local component of an additive character of the adeles at a finite place. -/
theorem kpAdeleSingle_finite (x : placeCompletion K (.inl v)) :
    kpAdeleSingle (.inl v) x = finiteAdditiveInclusion K v (finitePlaceCompletionRingEquiv v x) := by
  classical
  apply Prod.ext
  · funext w
    change RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inl v) x (.inr w) = 0
    rw [RestrictedProduct.single_eq_of_ne _ _ (by simp)]
  · apply FiniteAdeleRing.ext K
    intro w
    change finitePlaceCompletionRingEquiv w
      (RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inl v) x (.inl w)) =
        Pi.single (M := FiniteCompletion K) v (finitePlaceCompletionRingEquiv v x) w
    by_cases h : w = v
    · subst w
      rw [RestrictedProduct.single_eq_same, Pi.single_eq_same]
    · rw [RestrictedProduct.single_eq_of_ne _ _ (Sum.inl_injective.ne h),
        Pi.single_eq_of_ne h]
      change (finitePlaceCompletionRingEquiv w) (0 : (HeightOneSpectrum.adicAbv K w).Completion) = 0
      exact (finitePlaceCompletionRingEquiv w).map_zero

theorem ringEquiv_mem_integers_iff (x : placeCompletion K (.inl v)) :
    finitePlaceCompletionRingEquiv v x ∈ v.adicCompletionIntegers K ↔
      x ∈ kpNumberFieldIntegralRings (K := K) (.inl v) :=
  (finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
    ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
      (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans
        (mem_kpNumberFieldIntegralRings_iff_norm v x).symm)

variable (ψ : AddChar (Adeles K) Circle) {S : Finset (Langlands.Global.FinitePlace K)}

/-- Outside `S` the conductor of the local component of `ψ` is the ring of integers. -/
theorem conductor_iff (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hv : v ∉ S)
    (x : placeCompletion K (.inl v)) :
    (∀ y ∈ kpNumberFieldIntegralRings (K := K) (.inl v),
      ψ (kpAdeleSingle (.inl v) (x * y)) = 1) ↔
      x ∈ kpNumberFieldIntegralRings (K := K) (.inl v) := by
  refine Iff.trans ?_ (ringEquiv_mem_integers_iff v x)
  refine Iff.trans ?_ (hψ.2.2.2 v hv _)
  constructor
  · intro h y
    obtain ⟨y', hy'def⟩ : ∃ y' : placeCompletion K (.inl v),
        y' = (finitePlaceCompletionRingEquiv v).symm y := ⟨_, rfl⟩
    have hy : y' ∈ kpNumberFieldIntegralRings (K := K) (.inl v) := by
      refine (ringEquiv_mem_integers_iff v _).mp ?_
      rw [hy'def, RingEquiv.apply_symm_apply]
      exact y.property
    have := h _ hy
    rw [kpAdeleSingle_finite] at this
    have h2 : finitePlaceCompletionRingEquiv v (x * y') =
        finitePlaceCompletionRingEquiv v x * y := by
      refine (map_mul _ x y').trans ?_
      rw [hy'def]
      exact congrArg (fun z => finitePlaceCompletionRingEquiv v x * z)
        (RingEquiv.apply_symm_apply _ _)
    exact (congrArg (fun z => ψ (finiteAdditiveInclusion K v z)) h2).symm.trans this
  · intro h y hy
    rw [kpAdeleSingle_finite]
    exact (congrArg (fun z => ψ (finiteAdditiveInclusion K v z)) (map_mul _ x y)).trans
      (h ⟨_, (ringEquiv_mem_integers_iff v y).mpr hy⟩)

theorem addChar_eq_one_of_mem (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hv : v ∉ S)
    {x : placeCompletion K (.inl v)} (hx : x ∈ kpNumberFieldIntegralRings (K := K) (.inl v)) :
    ψ (kpAdeleSingle (.inl v) x) = 1 := by
  have h := (conductor_iff v ψ hψ hv 1).mpr (one_mem _) x hx
  rwa [one_mul] at h

attribute [local instance] placeValuativeRel placeIsNonarchimedeanLocalField

/-- The local component of `ψ`, as a complex additive character. -/
def localAddChar (v : Langlands.Global.FinitePlace K) : AddChar (placeCompletion K (.inl v)) ℂ :=
  Circle.coeHom.compAddChar (ψ.compAddMonoidHom (kpAdeleSingle (.inl v)))

theorem localAddChar_apply (x : placeCompletion K (.inl v)) :
    localAddChar ψ v x = ((ψ (kpAdeleSingle (.inl v) x) : Circle) : ℂ) := rfl

theorem norm_localAddChar (x : placeCompletion K (.inl v)) : ‖localAddChar ψ v x‖ = 1 := by
  rw [localAddChar_apply]
  exact Circle.norm_coe _

theorem localAddChar_eq_one (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hv : v ∉ S)
    {x : placeCompletion K (.inl v)} (hx : x ∈ FML.lattice (placeCompletion K (.inl v)) 0) :
    localAddChar ψ v x = 1 := by
  rw [localAddChar_apply, addChar_eq_one_of_mem v ψ hψ hv
    ((mem_integralRing_iff_mem_lattice' v x).mpr hx), Circle.coe_one]

theorem exists_localAddChar_ne_one (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (hv : v ∉ S) :
    ∃ y₀ : placeCompletion K (.inl v),
      ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) y₀ ∧
        localAddChar ψ v y₀ ≠ 1 := by
  set π := LocalField.uniformizer (placeCompletion K (.inl v))
  have hπ : FML.ord _ π = 1 := LocalField.ord_uniformizer _
  have hord : FML.ord _ π⁻¹ = ((-1 : ℤ) : WithTop ℤ) := by
    rw [(FML.ord _).map_inv, hπ]
    rfl
  have hnot : π⁻¹ ∉ kpNumberFieldIntegralRings (K := K) (.inl v) := by
    intro h
    have h' := (mem_integralRing_iff_ord' v _).mp h
    rw [hord] at h'
    exact absurd (WithTop.coe_le_coe.mp h') (by omega)
  replace hnot := mt (conductor_iff v ψ hψ hv π⁻¹).mp hnot
  push Not at hnot
  obtain ⟨y, hy, hne⟩ := hnot
  refine ⟨π⁻¹ * y, ?_, ?_⟩
  · rw [FML.ord_mul, hord]
    have hy' : 0 ≤ FML.ord _ y := (mem_integralRing_iff_ord' v y).mp hy
    simpa using add_le_add_right hy' ((-1 : ℤ) : WithTop ℤ)
  · intro h
    exact hne (Circle.coe_eq_one.mp h)

end Character

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
