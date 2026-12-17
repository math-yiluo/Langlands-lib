import Langlands.Ngo.DeltaCodimension.KummerSeries
import Langlands.LocalField.TameLaurentCoordinates
import Langlands.LocalField.TameLaurentGenerator

/-! # Kummer coordinates for the disc in the separable closure -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Local Langlands.LocalField.TameLaurent Module PowerSeries

variable {k : Type*} [Field k] {ℓ : ℕ} {σ : Inertia k} {ζ : k}

local notation "R" => PowerSeries k
local notation "F" => LaurentSeries k
local notation "Ω" => GeometricClosure k

private lemma radical_ne_zero (hℓ : 0 < ℓ) {x : Ω} (hx : x ^ ℓ = parameter k) : x ≠ 0 := by
  have ht : parameter k ≠ 0 := by
    unfold parameter
    apply (map_ne_zero _).mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr X_ne_zero
  rintro rfl
  exact ht (hx.symm.trans (zero_pow hℓ.ne'))

/-- Restricting the first `ℓ` powers of the rotation gives distinct embeddings. -/
private lemma radical_degree (hℓ : 0 < ℓ) (hζ : IsPrimitiveRoot ζ ℓ)
    (hs : ActsBy k σ ℓ ζ) {x : Ω} (hx : x ^ ℓ = parameter k) :
    finrank F (IntermediateField.adjoin F {x}) = ℓ := by
  classical
  let L := IntermediateField.adjoin F {x}
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hi
  apply le_antisymm
  · let t := algebraMap R F X
    have hroot : Polynomial.aeval x (Polynomial.X ^ ℓ - Polynomial.C t) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
      exact hx
    rw [IntermediateField.adjoin.finrank hi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F x hroot)
      (Polynomial.monic_X_pow_sub_C t hℓ.ne').ne_zero).trans_eq Polynomial.natDegree_X_pow_sub_C
  · have hpow (i : ℕ) : (σ ^ i) x = constantMap k ζ ^ i * x := by
      induction i with
      | zero => rw [pow_zero, pow_zero, one_mul]; rfl
      | succ i ih =>
        have hc : σ (constantMap k ζ) = constantMap k ζ := σ.commutes _
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, hs x hx, pow_succ,
          mul_assoc]
    let f : Fin ℓ → (L →ₐ[F] Ω) := fun i => (σ ^ i.val).toAlgHom.comp L.val
    have hf : Function.Injective f := by
      intro i j hij
      have he := DFunLike.congr_fun hij (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : L)
      change (σ ^ i.val) x = (σ ^ j.val) x at he
      rw [hpow, hpow] at he
      exact Fin.ext ((hζ.map_of_injective (constantMap k).injective).pow_inj i.isLt j.isLt
        (mul_right_cancel₀ (radical_ne_zero hℓ hx) he))
    simpa only [Nat.card_fin] using
      (Nat.card_le_card_of_injective f hf).trans (card_algHom_le_finrank F L Ω)

/-- Fixing one radical is equivalent to fixing every radical at this level. -/
private lemma radical_fixed (hℓ : 0 < ℓ) (hζ : IsPrimitiveRoot ζ ℓ)
    {x : Ω} (hx : x ^ ℓ = parameter k) (z : Ω) :
    z ∈ IntermediateField.adjoin F {x} ↔ ∀ τ : Inertia k, ActsBy k τ ℓ 1 → τ z = z := by
  let L := IntermediateField.adjoin F {x}
  have he (τ : Inertia k) : τ ∈ L.fixingSubgroup ↔ ActsBy k τ ℓ 1 := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      let : NeZero ℓ := ⟨hℓ.ne'⟩
      have hx0 := radical_ne_zero hℓ hx
      have hratio : (y / x) ^ ℓ = 1 := by
        rw [div_pow, hy, ← hx, div_self (pow_ne_zero _ hx0)]
      obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (constantMap k).injective).eq_pow_of_pow_eq_one hratio
      have hc : τ (constantMap k ζ) = constantMap k ζ := τ.commutes _
      rw [← (eq_div_iff hx0).mp hi, map_mul, map_pow, hc,
        h x (IntermediateField.mem_adjoin_simple_self F x), map_one, one_mul]
    · intro h y hy
      have hτ : τ.toAlgHom.comp L.val = L.val := by
        apply IntermediateField.adjoin_algHom_ext F
        intro w hw
        have hwx : w = x := hw
        subst w
        change τ x = x
        simpa only [map_one, one_mul] using h x hx
      exact DFunLike.congr_fun hτ (⟨y, hy⟩ : L)
  change z ∈ L ↔ _
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  simp only [he]

section Order

variable {e : PowerSeries k →+* GeometricClosure k} (he : Function.Injective e)
    (hi : ∀ z, z ∈ Set.range e ↔ DiscIntegral z ∧ ∀ τ : Inertia k, ActsBy k τ ℓ 1 → τ z = z)

include he hi

/-- Quotients of images are still fixed, so integrality tests divisibility. -/
private lemma quotient_integral (a b : R) (hb : b ≠ 0) :
    DiscIntegral (e a / e b) ↔ b ∣ a := by
  have hfix (f : R) := ((hi (e f)).mp ⟨f, rfl⟩).2
  have hb' : e b ≠ 0 := (map_ne_zero_iff e he).mpr hb
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (hi _).mpr ⟨h, fun τ hτ => by
      rw [map_div₀, hfix a τ hτ, hfix b τ hτ]⟩
    refine ⟨c, he ?_⟩
    rw [map_mul, mul_comm, (eq_div_iff hb').mp hc]
  · rintro ⟨c, rfl⟩
    apply ((hi _).mp _).1
    exact ⟨c, (eq_div_iff hb').mpr (by rw [map_mul, mul_comm])⟩

private lemma scaled_order (hℓ : 0 < ℓ) (hx : e X ^ ℓ = parameter k) (a : R) (m : ℕ) :
    HasScaledOrder ℓ m (e a) ↔ a.order = ↑m := by
  by_cases ha : a = 0
  · simp [ha, HasScaledOrder]
  have ht : e ((X ^ m : R) ^ ℓ) = parameter k ^ m := by
    rw [map_pow, map_pow, ← pow_mul, Nat.mul_comm, pow_mul, hx]
  rw [HasScaledOrder, ← ht, ← map_pow, and_iff_right hℓ,
    and_iff_right ((map_ne_zero_iff e he).mpr ha),
    quotient_integral he hi _ _ (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)),
    quotient_integral he hi _ _ (pow_ne_zero _ ha), dvd_dvd_iff_associated]
  constructor
  · rintro ⟨u, hu⟩
    have ho := congrArg PowerSeries.order hu
    rw [order_mul, order_zero_of_isUnit u.isUnit, add_zero, order_pow, order_X_pow,
      order_pow, ← coe_toNat_order ha, nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul,
      ← Nat.cast_mul, Nat.cast_inj] at ho
    rw [← coe_toNat_order ha, Nat.eq_of_mul_eq_mul_left hℓ ho.symm]
  · intro ho
    apply Associated.pow_pow
    obtain ⟨u, hu⟩ := isUnit_divided_by_X_pow_order ha
    refine ⟨u, ?_⟩
    rw [hu]
    simpa only [ho, ENat.toNat_natCast] using X_pow_order_mul_divXPowOrder (f := a)

end Order

section Coordinates

variable (L : IntermediateField (LaurentSeries k) (GeometricClosure k))
    [Algebra (PowerSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L]

local notation "S" => integralClosure (PowerSeries k) L
local notation "d" => finrank (LaurentSeries k) L

/-- The base map and the inclusion of the intermediate field form a commuting square. -/
private lemma include_base (a : R) : L.val (algebraMap R L a) = algebraMap F Ω (a : F) := by
  rw [IsScalarTower.algebraMap_apply R F L]
  exact L.val.commutes _

private lemma include_C (a : k) : L.val (algebraMap R L (C a)) = constantMap k a := by
  rw [include_base, constantMap, RingHom.comp_apply, coe_C, LaurentSeries.algebraMap_apply]

private lemma include_integral (z : L) : DiscIntegral (L.val z) ↔ IsIntegral R z := by
  let : Algebra R Ω := Algebra.compHom Ω (algebraMap R F)
  let : IsScalarTower R F Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact isIntegral_algHom_iff (L.val.restrictScalars R) L.val.injective

variable [FiniteDimensional (LaurentSeries k) L]

/-- The prescribed inertia element and the coordinate rotation agree on a generator. -/
private lemma coordinate_rotation (c : Coordinates k L) (hζ : IsPrimitiveRoot ζ d)
    (hs : ActsBy k σ d ζ) (a : S) :
    σ (L.val a.val) = L.val (c.integerEquiv.symm
      (PowerSeries.mk fun j => ζ ^ j * coeff j (c.integerEquiv a))).val := by
  obtain ⟨_, g, _, _, hg, hc⟩ := generator c ζ hζ
  have hroot : L.val c.u ^ d = parameter k := by
    rw [← map_pow, c.pow_eq, include_base]
    rfl
  have hcomp : σ.toAlgHom.comp L.val = L.val.comp g.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp c.adjoin_eq)
    intro w hw
    have hw' : w = c.u := hw
    subst w
    change σ (L.val c.u) = L.val (g c.u)
    rw [hs _ hroot, hg, map_mul, include_C]
  let b : S := ⟨g a.val, a.property.map g.toAlgHom⟩
  have hb : c.integerEquiv b = PowerSeries.mk (fun j => ζ ^ j * coeff j (c.integerEquiv a)) := by
    ext j
    rw [coeff_mk]
    exact hc a j
  rw [← hb, RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hcomp a.val

private lemma from_coordinates (c : Coordinates k L) (hζ : IsPrimitiveRoot ζ d)
    (hs : ActsBy k σ d ζ)
    (hL : ∀ z, z ∈ L ↔ ∀ τ : Inertia k, ActsBy k τ d 1 → τ z = z) :
    Nonempty (KummerSeries k d σ ζ) := by
  let ι : S →+* Ω := L.val.toRingHom.comp (integralClosure R L).val.toRingHom
  let e : R →+* Ω := ι.comp c.integerEquiv.symm.toRingHom
  have he : Function.Injective e := by
    intro a b hab
    exact c.integerEquiv.symm.injective (Subtype.ext (L.val.injective hab))
  have hι (a : S) : e (c.integerEquiv a) = L.val a.val := by
    change ι (c.integerEquiv.symm (c.integerEquiv a)) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hi (z : Ω) : z ∈ Set.range e ↔ DiscIntegral z ∧
      ∀ τ : Inertia k, ActsBy k τ d 1 → τ z = z := by
    rw [← hL]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := c.integerEquiv.surjective a
      rw [hι]
      exact ⟨(include_integral L b.val).mpr b.property, b.val.property⟩
    · rintro ⟨hz, hzL⟩
      let b : S := ⟨⟨z, hzL⟩, (include_integral L ⟨z, hzL⟩).mp hz⟩
      exact ⟨c.integerEquiv b, hι b⟩
  have hx : e X ^ d = parameter k := by
    rw [← c.integerEquiv_u, hι]
    change L.val c.u ^ d = _
    rw [← map_pow, c.pow_eq, include_base]
    rfl
  refine ⟨⟨finrank_pos, e, he, ?_, ?_, ?_, hi, scaled_order he hi finrank_pos hx⟩⟩
  · intro a
    rw [← c.integerEquiv_C a, hι]
    exact include_C L a
  · intro a
    rw [← c.integerEquiv_base a, hι]
    exact include_base L a
  · intro a
    obtain ⟨b, rfl⟩ := c.integerEquiv.surjective a
    rw [hι]
    exact coordinate_rotation L c hζ hs b

end Coordinates

/-- Integral coordinates with the specified inertia action and normalized order. -/
theorem kummerSeries : KummerSeriesStatement := by
  intro k _ _ ℓ hn σ ζ hζ hs
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  let : IsSepClosed (GeometricClosure k) := IsSepClosure.sep_closed (LaurentSeries k)
  let : NeZero (ℓ : GeometricClosure k) := ⟨by
    rw [← map_natCast (constantMap k)]
    exact (map_ne_zero (constantMap k)).mpr hn⟩
  obtain ⟨x, hx⟩ := IsSepClosed.exists_pow_nat_eq (parameter k) ℓ
  let L := IntermediateField.adjoin (LaurentSeries k) {x}
  let : FiniteDimensional (LaurentSeries k) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : Algebra (PowerSeries k) L := Algebra.compHom L (algebraMap (PowerSeries k) (LaurentSeries k))
  let : IsScalarTower (PowerSeries k) (LaurentSeries k) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hd : finrank (LaurentSeries k) L = ℓ := radical_degree hℓ hζ hs hx
  have hL := radical_fixed hℓ hζ hx
  obtain ⟨c⟩ := coordinates k L (by rw [hd]; exact hn)
  rw [← hd] at hζ hs hL ⊢
  exact from_coordinates L c hζ hs hL

end Langlands.Ngo.DeltaCodimension
