import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionIdeal

/-! # Local data of the rank-two Gauss sum expansion: levels, volumes and the argument -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory IsDedekindDomain
open Langlands.Global
open KTheory (placeCompletion)
open scoped NumberField

attribute [local instance] placeValuativeRel placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The order at `v` of the image of a nonzero integer of `K`. -/
theorem ord_algebraMap_integer (v : FinitePlace K) {a : 𝓞 K} (ha : a ≠ 0) {k : ℕ}
    (hk : v.intValuation a = WithZero.exp (-(k : ℤ))) :
    FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) (a : K)) =
      ((k : ℤ) : WithTop ℤ) := by
  have ha' : ((a : 𝓞 K) : K) ≠ 0 := by
    intro h
    exact ha (by exact_mod_cast h)
  rw [ord_algebraMap' v ha', show ((a : 𝓞 K) : K) = algebraMap (𝓞 K) K a from rfl,
    HeightOneSpectrum.valuation_of_algebraMap, hk, WithZero.log_exp, neg_neg]

theorem exists_intValuation_eq_exp (v : FinitePlace K) {a : 𝓞 K} (ha : a ≠ 0) :
    ∃ k : ℕ, v.intValuation a = WithZero.exp (-(k : ℤ)) :=
  ⟨_, v.intValuation_if_neg ha⟩

theorem le_add_of_le_of_nonneg {e : ℤ} {o p : WithTop ℤ} (ho : ((e : ℤ) : WithTop ℤ) ≤ o)
    (hp : ((0 : ℤ) : WithTop ℤ) ≤ p) : ((e : ℤ) : WithTop ℤ) ≤ o + p := by
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    induction p using WithTop.recTopCoe with
    | top => simp
    | coe q =>
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by
        have h1 := WithTop.coe_le_coe.mp ho
        have h2 := WithTop.coe_le_coe.mp hp
        omega)

/-- **The level ideal as a lattice.** At a place of `S`, if the level ideal consists of the
products of the elements of `𝔄` with the integers, it is the lattice of order `e_v`. -/
theorem mem_idealAt_iff_lattice {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) (v : FinitePlace K)
    (I : Ideal (kpNumberFieldIntegralRings (K := K) (.inl v)))
    (hI : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ I ↔ ∃ a ∈ 𝔄,
      ∃ z : kpNumberFieldIntegralRings (K := K) (.inl v),
        (x : placeCompletion K (.inl v)) =
          algebraMap K (placeCompletion K (.inl v)) ((a : 𝓞 K) : K) * z)
    (y : placeCompletion K (.inl v)) :
    (∃ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ I ∧
      (x : placeCompletion K (.inl v)) = y) ↔
      y ∈ FML.lattice (placeCompletion K (.inl v)) (idealOrder 𝔄 v : ℤ) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, z, hxz⟩ := (hI x).mp hx
    rw [FML.mem_lattice, hxz, FML.ord_mul]
    have hz : ((0 : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v))
        (z : placeCompletion K (.inl v)) := (mem_integralRing_iff_ord' v _).mp z.2
    by_cases ha0 : a = 0
    · rw [ha0]
      simp
    · obtain ⟨k, hk⟩ := exists_intValuation_eq_exp v ha0
      have hle := intValuation_le_of_mem h𝔄 v ha
      rw [hk, WithZero.exp_le_exp] at hle
      refine le_add_of_le_of_nonneg ?_ hz
      rw [ord_algebraMap_integer v ha0 hk]
      exact WithTop.coe_le_coe.mpr (by omega)
  · intro hy
    obtain ⟨a₀, ha₀, hval⟩ := exists_intValuation_eq h𝔄 v
    have ha₀0 : a₀ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hval
      exact WithZero.exp_ne_zero hval.symm
    set c := algebraMap K (placeCompletion K (.inl v)) ((a₀ : 𝓞 K) : K) with hcdef
    have hc : FML.ord (placeCompletion K (.inl v)) c = ((idealOrder 𝔄 v : ℤ) : WithTop ℤ) :=
      ord_algebraMap_integer v ha₀0 hval
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, FML.ord_zero] at hc
      exact WithTop.top_ne_coe hc
    have hy' : ((idealOrder 𝔄 v : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v)) y := hy
    have hyO : y ∈ kpNumberFieldIntegralRings (K := K) (.inl v) :=
      (mem_integralRing_iff_ord' v y).mpr (le_trans (WithTop.coe_le_coe.mpr (by omega)) hy')
    have hzO : c⁻¹ * y ∈ kpNumberFieldIntegralRings (K := K) (.inl v) := by
      refine (mem_integralRing_iff_ord' v _).mpr ?_
      rw [FML.ord_mul, (FML.ord _).map_inv, hc]
      revert hy'
      generalize FML.ord (placeCompletion K (.inl v)) y = o
      intro hy'
      induction o using WithTop.recTopCoe with
      | top => simp
      | coe m =>
        rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp hy'; omega)
    refine ⟨⟨y, hyO⟩, (hI _).mpr ⟨a₀, ha₀, ⟨c⁻¹ * y, hzO⟩, ?_⟩, rfl⟩
    change y = c * (c⁻¹ * y)
    rw [mul_inv_cancel_left₀ hc0]

/-- Elements of a lattice of positive order are topologically nilpotent: `1 + x` is a unit. -/
theorem isUnit_one_add_of_lattice (v : FinitePlace K)
    (x : kpNumberFieldIntegralRings (K := K) (.inl v)) {e : ℤ} (he : 1 ≤ e)
    (hx : (x : placeCompletion K (.inl v)) ∈ FML.lattice (placeCompletion K (.inl v)) e) :
    IsUnit (1 + x) := by
  have hx' : ((e : ℤ) : WithTop ℤ) ≤ FML.ord (placeCompletion K (.inl v))
      (x : placeCompletion K (.inl v)) := hx
  have hlt : FML.ord (placeCompletion K (.inl v)) (1 : placeCompletion K (.inl v)) <
      FML.ord (placeCompletion K (.inl v)) (x : placeCompletion K (.inl v)) := by
    rw [FML.ord_one]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hx'
  have hord : FML.ord (placeCompletion K (.inl v))
      ((1 : placeCompletion K (.inl v)) + (x : placeCompletion K (.inl v))) = 0 := by
    rw [(FML.ord _).map_add_eq_of_lt_left hlt, FML.ord_one]
  have hne : ((1 : placeCompletion K (.inl v)) + (x : placeCompletion K (.inl v))) ≠ 0 := by
    intro h
    rw [h, FML.ord_zero] at hord
    exact WithTop.top_ne_coe hord
  have hinv : ((1 : placeCompletion K (.inl v)) + (x : placeCompletion K (.inl v)))⁻¹ ∈
      kpNumberFieldIntegralRings (K := K) (.inl v) := by
    refine (mem_integralRing_iff_ord' v _).mpr ?_
    rw [(FML.ord _).map_inv, hord]
    simp
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  change ((1 : placeCompletion K (.inl v)) + (x : placeCompletion K (.inl v))) *
    ((1 : placeCompletion K (.inl v)) + (x : placeCompletion K (.inl v)))⁻¹ = 1
  exact mul_inv_cancel₀ hne

/-- **The volume of the integers outside `S`.** For the self-dual measure of a character of
conductor `𝒪_v`, the integers have volume one. -/
theorem vol_zero_eq_one (ψ : AddChar (Adeles K) Circle) {S : Finset (FinitePlace K)}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    {v : FinitePlace K} (hv : v ∉ S)
    (hμ : IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v)) :
    vol μ v 0 = 1 := by
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  obtain ⟨-, hdual⟩ := hμ
  have hset : {x : placeCompletion K (.inl v) | ∀ y ∈ kpNumberFieldIntegralRings (K := K) (.inl v),
      (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (x * y) = 1} =
        (kpNumberFieldIntegralRings (K := K) (.inl v) : Set (placeCompletion K (.inl v))) := by
    ext x
    exact conductor_iff v ψ hψ hv x
  have hlat : (FML.lattice (placeCompletion K (.inl v)) 0 : Set (placeCompletion K (.inl v))) =
      (kpNumberFieldIntegralRings (K := K) (.inl v) : Set (placeCompletion K (.inl v))) := by
    ext x
    exact (mem_integralRing_iff_mem_lattice' v x).symm
  rw [hset] at hdual
  have hreal := congrArg ENNReal.toReal hdual
  rw [ENNReal.toReal_mul, ENNReal.toReal_one] at hreal
  unfold vol
  rw [measureReal_def, hlat]
  have h0 : 0 ≤ ((μ v) (kpNumberFieldIntegralRings (K := K) (.inl v) :
      Set (placeCompletion K (.inl v)))).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- **Integrality of the argument outside `S`.** -/
theorem valuation_le_one_of_argument (ψ : AddChar (Adeles K) Circle) {S : Finset (FinitePlace K)}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥)
    (hS : ∀ v : FinitePlace K, v ∈ S ↔ 𝔄 ≤ v.asIdeal) {X : K}
    (hArg : IsKPRankTwoGaussArgument ψ 𝔄 X) {v : FinitePlace K} (hv : v ∉ S) :
    v.valuation K X ≤ 1 := by
  obtain ⟨a₀, ha₀, hval⟩ := exists_intValuation_eq h𝔄 v
  rw [idealOrder_eq_zero h𝔄 (fun h => hv ((hS v).mpr h)), Nat.cast_zero, neg_zero,
    WithZero.exp_zero] at hval
  have hmem := (hψ.2.2.2 v hv (algebraMap K (FiniteCompletion K v) (X * ((a₀ : 𝓞 K) : K)))).mp
    (fun y => hArg v ⟨a₀, ha₀⟩ y)
  have hv' : Valued.v (algebraMap K (FiniteCompletion K v) (X * ((a₀ : 𝓞 K) : K))) =
      v.valuation K (X * ((a₀ : 𝓞 K) : K)) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, hv', map_mul,
    show ((a₀ : 𝓞 K) : K) = algebraMap (𝓞 K) K a₀ from rfl,
    HeightOneSpectrum.valuation_of_algebraMap, hval, mul_one] at hmem
  exact hmem

theorem localAddChar_algebraMap_mul (ψ : AddChar (Adeles K) Circle) (v : FinitePlace K) (b : K)
    (z : placeCompletion K (.inl v)) :
    localAddChar ψ v (algebraMap K (placeCompletion K (.inl v)) b * z) =
      ((ψ (HeckeFunctionalEquation.finiteAdditiveInclusion K v
        (algebraMap K (FiniteCompletion K v) b * finitePlaceCompletionRingEquiv v z)) : Circle) :
          ℂ) := by
  have h1 : finitePlaceCompletionRingEquiv v (algebraMap K (placeCompletion K (.inl v)) b * z) =
      algebraMap K (FiniteCompletion K v) b * finitePlaceCompletionRingEquiv v z :=
    (map_mul (finitePlaceCompletionRingEquiv v) _ _).trans
      (congrArg (· * _) (completionRingEquiv_algebraMap v b))
  rw [localAddChar_apply, kpAdeleSingle_finite]
  exact congrArg (fun w => ((ψ (HeckeFunctionalEquation.finiteAdditiveInclusion K v w) : Circle) :
    ℂ)) h1

/-- **The argument condition at a place of `S`.** If `X 𝔄 𝒪_v` lies in the kernel of `ψ_v`, then
`ψ_v` is trivial on the lattice of order `e_v + ord_v(X)`. -/
theorem localAddChar_eq_one_of_argument (ψ : AddChar (Adeles K) Circle) {𝔄 : Ideal (𝓞 K)}
    (h𝔄 : 𝔄 ≠ ⊥) {X : K} (hArg : IsKPRankTwoGaussArgument ψ 𝔄 X) (v : FinitePlace K)
    {l : ℤ} (hl : FML.ord (placeCompletion K (.inl v))
      (algebraMap K (placeCompletion K (.inl v)) X) = ((l : ℤ) : WithTop ℤ))
    (x : placeCompletion K (.inl v))
    (hx : x ∈ FML.lattice (placeCompletion K (.inl v)) ((idealOrder 𝔄 v : ℤ) + l)) :
    localAddChar ψ v (-x) = 1 := by
  obtain ⟨a₀, ha₀, hval⟩ := exists_intValuation_eq h𝔄 v
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  set c := algebraMap K (placeCompletion K (.inl v)) (X * ((a₀ : 𝓞 K) : K)) with hcdef
  have hc : FML.ord (placeCompletion K (.inl v)) c =
      (((idealOrder 𝔄 v : ℤ) + l : ℤ) : WithTop ℤ) := by
    rw [hcdef, map_mul, FML.ord_mul, hl, ord_algebraMap_integer v ha₀0 hval, ← WithTop.coe_add,
      add_comm]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, FML.ord_zero] at hc
    exact WithTop.top_ne_coe hc
  have hx' : (((idealOrder 𝔄 v : ℤ) + l : ℤ) : WithTop ℤ) ≤
      FML.ord (placeCompletion K (.inl v)) x := hx
  have hzO : c⁻¹ * -x ∈ kpNumberFieldIntegralRings (K := K) (.inl v) := by
    refine (mem_integralRing_iff_ord' v _).mpr ?_
    rw [FML.ord_mul, (FML.ord _).map_inv, hc, FML.ord_neg]
    revert hx'
    generalize FML.ord (placeCompletion K (.inl v)) x = o
    intro hx'
    induction o using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp hx'; omega)
  have hxz : -x = c * (c⁻¹ * -x) := by rw [mul_inv_cancel_left₀ hc0]
  rw [hxz, hcdef, localAddChar_algebraMap_mul]
  have h := hArg v ⟨a₀, ha₀⟩ ⟨finitePlaceCompletionRingEquiv v (c⁻¹ * -x),
    (ringEquiv_mem_integers_iff v _).mpr hzO⟩
  rw [h, Circle.coe_one]

/-- **Failure of the argument condition.** If `X 𝔄 𝒪_v` is not in the kernel of `ψ_v` at some
finite place `v`, then some element `X a z` with `a ∈ 𝔄` and `z ∈ 𝒪_v` has `ψ_v(X a z) ≠ 1`. -/
theorem exists_of_not_argument (ψ : AddChar (Adeles K) Circle) {𝔄 : Ideal (𝓞 K)} {X : K}
    (h : ¬ IsKPRankTwoGaussArgument ψ 𝔄 X) :
    ∃ v : FinitePlace K, ∃ a ∈ 𝔄, ∃ z ∈ kpNumberFieldIntegralRings (K := K) (.inl v),
      localAddChar ψ v (algebraMap K (placeCompletion K (.inl v)) (X * ((a : 𝓞 K) : K)) * z) ≠ 1 := by
  unfold IsKPRankTwoGaussArgument at h
  push Not at h
  obtain ⟨v, ⟨a, ha⟩, y, hy⟩ := h
  obtain ⟨z, hz⟩ : ∃ z : placeCompletion K (.inl v),
      finitePlaceCompletionRingEquiv v z = (y : FiniteCompletion K v) :=
    ⟨(finitePlaceCompletionRingEquiv v).symm (y : FiniteCompletion K v),
      (finitePlaceCompletionRingEquiv v).apply_symm_apply _⟩
  refine ⟨v, a, ha, z, (ringEquiv_mem_integers_iff v z).mp (by rw [hz]; exact y.2), ?_⟩
  rw [localAddChar_algebraMap_mul, hz]
  intro h1
  exact hy (Circle.coe_inj.mp (h1.trans Circle.coe_one.symm))

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
