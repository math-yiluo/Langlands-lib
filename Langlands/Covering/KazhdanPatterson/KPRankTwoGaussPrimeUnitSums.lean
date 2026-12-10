import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumFactorization

/-! # Sums over the units modulo a prime power of the ring of `S`-integers -/

noncomputable section

set_option autoImplicit false

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global
open scoped NumberField WithZero

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussPrime

open KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

theorem lt_exp_iff_le_exp_sub_one {γ : ℤᵐ⁰} {a : ℤ} :
    γ < WithZero.exp a ↔ γ ≤ WithZero.exp (a - 1) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp only [WithZero.exp_pos, zero_le]
  · rw [← WithZero.exp_log hγ, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

theorem exp_neg_lt_one {k : ℕ} (hk : 1 ≤ k) : WithZero.exp (-(k : ℤ)) < 1 := by
  rw [WithZero.exp_lt_one_iff]
  omega

/-- Strong approximation at one place: an algebraic integer close to a `w`-integral element. -/
theorem exists_integer_near (w : FinitePlace K) {z : K} (hz : w.valuation K z ≤ 1) (k : ℕ) :
    ∃ x : 𝓞 K, w.valuation K (algebraMap (𝓞 K) K x - z) ≤ WithZero.exp (-(k : ℤ)) := by
  obtain ⟨x, hx⟩ := exists_integer_approx {w} (fun v => algebraMap K (FiniteCompletion K v) z)
    (fun v hv => by
      rw [Finset.mem_singleton.mp hv]
      exact (valuedAdicCompletion_eq_valuation' w z).trans_le hz)
    (fun _ => -(k : ℤ)) (fun _ _ => by omega)
  refine ⟨x, ?_⟩
  have h := hx w (Finset.mem_singleton_self w)
  rw [← map_sub] at h
  have hval : Valued.v (algebraMap K (FiniteCompletion K w) (algebraMap (𝓞 K) K x - z)) =
      w.valuation K (algebraMap (𝓞 K) K x - z) :=
    valuedAdicCompletion_eq_valuation' w _
  rw [hval] at h
  exact h

section ValIdeal

variable {S : Finset (FinitePlace K)} {w : FinitePlace K}

/-- The ideal of `S`-integers whose `w`-adic valuation is at most `exp (-k)`. -/
def valIdeal (S : Finset (FinitePlace K)) (w : FinitePlace K) (hw : w ∉ S) (k : ℕ) :
    Ideal R[S] where
  carrier := {x | w.valuation K (x : K) ≤ WithZero.exp (-(k : ℤ))}
  add_mem' {x y} hx hy := by
    change w.valuation K ((x : K) + (y : K)) ≤ _
    exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  zero_mem' := by
    change w.valuation K 0 ≤ _
    simp
  smul_mem' a x hx := by
    change w.valuation K ((a : K) * (x : K)) ≤ _
    rw [map_mul]
    exact (mul_le_of_le_one_left' (a.property w hw)).trans hx

theorem mem_valIdeal {hw : w ∉ S} {k : ℕ} {x : R[S]} :
    x ∈ valIdeal S w hw k ↔ w.valuation K (x : K) ≤ WithZero.exp (-(k : ℤ)) := Iff.rfl

theorem localIdeal_eq_valIdeal (c : R[S]) (hc : c ≠ 0) (hw : w ∉ S) :
    localIdeal c w hw = valIdeal S w hw (localOrder c hc w) := by
  ext x
  rw [mem_localIdeal, mem_valIdeal, valuation_eq_exp_localOrder c hc hw]

/-- Reduction from algebraic integers modulo `𝔭 ^ k` to `S`-integers modulo `valIdeal`. -/
def integerMap (S : Finset (FinitePlace K)) (w : FinitePlace K) (hw : w ∉ S) (k : ℕ) :
    𝓞 K ⧸ w.asIdeal ^ k →+* R[S] ⧸ valIdeal S w hw k :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap (𝓞 K) R[S])) fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [mem_valIdeal]
      change w.valuation K (algebraMap (𝓞 K) K x) ≤ _
      rw [valuation_of_algebraMap]
      exact (intValuation_le_pow_iff_mem w x k).mpr hx)

theorem integerMap_bijective (hw : w ∉ S) (k : ℕ) : Function.Bijective (integerMap S w hw k) := by
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [integerMap, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      RingHom.comp_apply, Ideal.Quotient.eq, mem_valIdeal, ← map_sub] at hab
    rw [Ideal.Quotient.eq]
    change w.valuation K (algebraMap (𝓞 K) K (x - x')) ≤ _ at hab
    rw [valuation_of_algebraMap] at hab
    exact (intValuation_le_pow_iff_mem w _ k).mp hab
  · intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := exists_integer_near w (a.property w hw) k
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [integerMap, Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.eq, mem_valIdeal]
    exact hx

instance finite_valQuotient {hw : w ∉ S} {k : ℕ} : Finite (R[S] ⧸ valIdeal S w hw k) := by
  have := finite_integerQuotient w k
  exact Finite.of_surjective _ (integerMap_bijective hw k).2

theorem card_valQuotient (hw : w ∉ S) (k : ℕ) :
    Nat.card (R[S] ⧸ valIdeal S w hw k) = Ideal.absNorm w.asIdeal ^ k := by
  rw [← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Equiv.ofBijective _ (integerMap_bijective hw k))).symm

theorem isUnit_mk_iff {hw : w ∉ S} {k : ℕ} (hk : 1 ≤ k) (x : R[S]) :
    IsUnit (Ideal.Quotient.mk (valIdeal S w hw k) x) ↔ w.valuation K (x : K) = 1 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hb
    have hlt : w.valuation K ((x : K) * (b' : K) - 1) < 1 :=
      (show w.valuation K ((x * b' - 1 : R[S]) : K) ≤ _ from hb).trans_lt (exp_neg_lt_one hk)
    have hprod : w.valuation K ((x : K) * (b' : K)) = 1 := by
      have := (w.valuation K).map_eq_of_sub_lt (x := 1) (y := (x : K) * (b' : K))
        (by rw [map_one]; exact hlt)
      rw [this, map_one]
    rw [map_mul] at hprod
    exact eq_one_of_one_le_mul_left (x.property w hw) (b'.property w hw) hprod.ge
  · intro h
    have hx0 : (x : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    obtain ⟨y, hy⟩ := exists_integer_near w (z := (x : K)⁻¹) (by rw [map_inv₀, h, inv_one]) k
    have hone : Ideal.Quotient.mk (valIdeal S w hw k) x *
        Ideal.Quotient.mk _ (algebraMap (𝓞 K) R[S] y) = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_valIdeal]
      change w.valuation K ((x : K) * algebraMap (𝓞 K) K y - 1) ≤ _
      have he : (x : K) * algebraMap (𝓞 K) K y - 1 =
          (x : K) * (algebraMap (𝓞 K) K y - (x : K)⁻¹) := by
        field_simp
      rw [he, map_mul, h, one_mul]
      exact hy
    exact isUnit_iff_exists_inv.mpr ⟨_, hone⟩

theorem valuation_residueLift {hw : w ∉ S} {k : ℕ} (hk : 1 ≤ k)
    {y : R[S] ⧸ valIdeal S w hw k} (hy : IsUnit y) :
    w.valuation K (residueLift y : K) = 1 := by
  rw [← isUnit_mk_iff hk, mk_residueLift]
  exact hy

end ValIdeal

/-- A function on `K` that is constant on the residue classes of `w`-adic units modulo
`exp (-k)`. -/
def IsLocallyConstantAt (w : FinitePlace K) (k : ℕ) (F : K → ℂ) : Prop :=
  ∀ d e : K, w.valuation K e = 1 → w.valuation K (d - e) ≤ WithZero.exp (-(k : ℤ)) → F d = F e

/-- The sum of `F` over chosen lifts of the units of `R[S]` modulo `valIdeal S w hw k`. -/
def unitSum (S : Finset (FinitePlace K)) (w : FinitePlace K) (hw : w ∉ S) (k : ℕ)
    (F : K → ℂ) : ℂ :=
  ∑ᶠ y : {y : R[S] ⧸ valIdeal S w hw k // IsUnit y}, F (residueLift y.1 : K)

section UnitSum

variable {S : Finset (FinitePlace K)} {w : FinitePlace K} {hw : w ∉ S} {k : ℕ}

theorem unitSum_congr (hk : 1 ≤ k) {F G : K → ℂ}
    (h : ∀ d : K, w.valuation K d = 1 → F d = G d) :
    unitSum S w hw k F = unitSum S w hw k G :=
  finsum_congr fun y => h _ (valuation_residueLift hk y.2)

theorem unitSum_mul_left (z : ℂ) (F : K → ℂ) :
    unitSum S w hw k (fun d => z * F d) = z * unitSum S w hw k F :=
  (mul_finsum _ z).symm

theorem unitSum_eq_zero_of_mul (S : Finset (FinitePlace K)) (w : FinitePlace K) (hw : w ∉ S)
    (k : ℕ) {F : K → ℂ} {z : ℂ} (hz : z ≠ 1) (h : unitSum S w hw k F = z * unitSum S w hw k F) :
    unitSum S w hw k F = 0 := by
  have h' : (1 - z) * unitSum S w hw k F = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hz.symm)

/-- Substitution `d ↦ a d` for a `w`-adic unit `a`. -/
theorem unitSum_comp_mul (hk : 1 ≤ k) {a : K} (ha : w.valuation K a = 1) {F : K → ℂ}
    (hF : IsLocallyConstantAt w k F) :
    unitSum S w hw k (fun d => F (a * d)) = unitSum S w hw k F := by
  obtain ⟨b, hb⟩ := exists_integer_near w (le_of_eq ha) k
  let b' : R[S] := algebraMap (𝓞 K) R[S] b
  have hbK : (b' : K) = algebraMap (𝓞 K) K b := rfl
  have hb' : w.valuation K (b' : K) = 1 := by
    rw [← ha]
    refine (w.valuation K).map_eq_of_sub_lt ?_
    rw [ha, hbK]
    exact hb.trans_lt (exp_neg_lt_one hk)
  have hu : IsUnit (Ideal.Quotient.mk (valIdeal S w hw k) b') := (isUnit_mk_iff hk b').mpr hb'
  let e : {y : R[S] ⧸ valIdeal S w hw k // IsUnit y} ≃
      {y : R[S] ⧸ valIdeal S w hw k // IsUnit y} :=
    (Units.mulLeft hu.unit).subtypeEquiv fun y => by
      change IsUnit y ↔ IsUnit (hu.unit * y : R[S] ⧸ valIdeal S w hw k)
      rw [Units.isUnit_units_mul]
  unfold unitSum
  conv_rhs => rw [← finsum_comp_equiv e]
  refine finsum_congr fun y => ?_
  have hy := valuation_residueLift hk y.2
  have hmk : Ideal.Quotient.mk (valIdeal S w hw k) (residueLift (e y).1) =
      Ideal.Quotient.mk (valIdeal S w hw k) (b' * residueLift y.1) := by
    rw [mk_residueLift, map_mul, mk_residueLift]
    rfl
  rw [Ideal.Quotient.eq, mem_valIdeal] at hmk
  have h1 : F (residueLift (e y).1 : K) = F ((b' : K) * (residueLift y.1 : K)) :=
    hF _ _ (by rw [map_mul, hb', hy, one_mul]) hmk
  have h2 : F ((b' : K) * (residueLift y.1 : K)) = F (a * (residueLift y.1 : K)) := by
    refine hF _ _ (by rw [map_mul, ha, hy, one_mul]) ?_
    rw [← sub_mul, map_mul, hy, mul_one, hbK]
    exact hb
  exact (h1.trans h2).symm

/-- Translation `d ↦ d + t` for an `S`-integer `t` of positive `w`-adic order. -/
theorem unitSum_comp_add (hk : 1 ≤ k) {t : R[S]} (ht : w.valuation K (t : K) < 1) {F : K → ℂ}
    (hF : IsLocallyConstantAt w k F) :
    unitSum S w hw k (fun d => F (d + t)) = unitSum S w hw k F := by
  have hunit (x : R[S]) : IsUnit (Ideal.Quotient.mk (valIdeal S w hw k) x) ↔
      IsUnit (Ideal.Quotient.mk (valIdeal S w hw k) (x + t)) := by
    rw [isUnit_mk_iff hk, isUnit_mk_iff hk]
    constructor
    · intro hx
      change w.valuation K ((x : K) + (t : K)) = 1
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact ht), hx]
    · intro hx
      have hx' : (x : K) = ((x : K) + (t : K)) + -(t : K) := by ring
      change w.valuation K ((x : K) + (t : K)) = 1 at hx
      rw [hx', Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hx]; exact ht), hx]
  let e : {y : R[S] ⧸ valIdeal S w hw k // IsUnit y} ≃
      {y : R[S] ⧸ valIdeal S w hw k // IsUnit y} :=
    (Equiv.addRight (Ideal.Quotient.mk (valIdeal S w hw k) t)).subtypeEquiv fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      change _ ↔ IsUnit (Ideal.Quotient.mk _ x + Ideal.Quotient.mk _ t)
      rw [← map_add]
      exact hunit x
  unfold unitSum
  conv_rhs => rw [← finsum_comp_equiv e]
  refine finsum_congr fun y => ?_
  have hy := valuation_residueLift hk y.2
  have hyt : w.valuation K ((residueLift y.1 : K) + (t : K)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact ht), hy]
  have hmk : Ideal.Quotient.mk (valIdeal S w hw k) (residueLift (e y).1) =
      Ideal.Quotient.mk (valIdeal S w hw k) (residueLift y.1 + t) := by
    rw [mk_residueLift, map_add, mk_residueLift]
    rfl
  rw [Ideal.Quotient.eq, mem_valIdeal] at hmk
  exact (hF _ _ hyt hmk).symm

/-- The sum does not depend on the ring of `S`-integers used to index the residue classes. -/
theorem unitSum_eq_of_subset {S S' : Finset (FinitePlace K)} (hSS : S ⊆ S') (hw' : w ∉ S')
    (hk : 1 ≤ k) {F : K → ℂ} (hF : IsLocallyConstantAt w k F) :
    unitSum S w (fun h => hw' (hSS h)) k F = unitSum S' w hw' k F := by
  have hle : R[S] ≤ R[S'] := fun x hx v hv => hx v (fun h => hv (hSS h))
  let ι : R[S] →+* R[S'] := (Subalgebra.inclusion hle).toRingHom
  have hι (x : R[S]) : ((ι x : R[S']) : K) = (x : K) := rfl
  let J := valIdeal S w (fun h => hw' (hSS h)) k
  let J' := valIdeal S' w hw' k
  have hJ : J ≤ J'.comap ι := fun x hx => by
    rw [Ideal.mem_comap, mem_valIdeal, hι]
    exact hx
  let f := Ideal.quotientMap J' ι hJ
  have hf : Function.Bijective f := by
    constructor
    · refine Ideal.quotientMap_injective' fun x hx => ?_
      rw [Ideal.mem_comap, mem_valIdeal, hι] at hx
      exact hx
    · intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, hx⟩ := exists_integer_near w (a.property w hw') k
      refine ⟨Ideal.Quotient.mk J (algebraMap (𝓞 K) R[S] x), ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, mem_valIdeal]
      exact hx
  let fe := RingEquiv.ofBijective f hf
  let e : {y : R[S] ⧸ J // IsUnit y} ≃ {y : R[S'] ⧸ J' // IsUnit y} :=
    fe.toEquiv.subtypeEquiv fun y => (MulEquiv.isUnit_map fe.toMulEquiv).symm
  unfold unitSum
  conv_rhs => rw [← finsum_comp_equiv e]
  refine finsum_congr fun y => ?_
  have hy := valuation_residueLift hk y.2
  have hmk : Ideal.Quotient.mk J' (residueLift (e y).1) = Ideal.Quotient.mk J' (ι (residueLift y.1)) := by
    rw [mk_residueLift, ← Ideal.quotientMap_mk (H := hJ), mk_residueLift]
    rfl
  rw [Ideal.Quotient.eq, mem_valIdeal] at hmk
  exact (hF _ _ hy hmk).symm

end UnitSum

section Level

variable {S : Finset (FinitePlace K)} {w : FinitePlace K} {hw : w ∉ S}

theorem valIdeal_mono {j k : ℕ} (hjk : j ≤ k) : valIdeal S w hw k ≤ valIdeal S w hw j :=
  fun _ hx => hx.trans (WithZero.exp_le_exp.mpr (by omega))

/-- Reduction from level `k` to level `j ≤ k`. -/
def levelMap (S : Finset (FinitePlace K)) (w : FinitePlace K) (hw : w ∉ S) {j k : ℕ}
    (hjk : j ≤ k) : R[S] ⧸ valIdeal S w hw k →+* R[S] ⧸ valIdeal S w hw j :=
  Ideal.Quotient.factor (valIdeal_mono hjk)

theorem levelMap_mk {j k : ℕ} (hjk : j ≤ k) (x : R[S]) :
    levelMap S w hw hjk (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x :=
  Ideal.Quotient.factor_mk _ x

theorem levelMap_surjective {j k : ℕ} (hjk : j ≤ k) : Function.Surjective (levelMap S w hw hjk) :=
  Ideal.Quotient.factor_surjective _

theorem isUnit_levelMap_iff {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (x : R[S] ⧸ valIdeal S w hw k) : IsUnit (levelMap S w hw hjk x) ↔ IsUnit x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [levelMap_mk, isUnit_mk_iff hj, isUnit_mk_iff (hj.trans hjk)]

/-- Every fibre of the reduction from level `k` to level `j` has `q ^ (k - j)` elements. -/
theorem card_levelMap_fiber {j k : ℕ} (hjk : j ≤ k) (z : R[S] ⧸ valIdeal S w hw j) :
    Nat.card {x : R[S] ⧸ valIdeal S w hw k // levelMap S w hw hjk x = z} =
      Ideal.absNorm w.asIdeal ^ (k - j) := by
  have hfib (z : R[S] ⧸ valIdeal S w hw j) :
      {x // levelMap S w hw hjk x = z} ≃ {x // levelMap S w hw hjk x = 0} := by
    let x₀ := (levelMap_surjective (hw := hw) hjk z).choose
    have hx₀ : levelMap S w hw hjk x₀ = z := (levelMap_surjective hjk z).choose_spec
    exact (Equiv.addRight (-x₀)).subtypeEquiv fun x => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective x₀
      rw [Equiv.coe_addRight, ← hx₀, ← hr₀, ← map_neg]
      beta_reduce
      rw [← map_add, levelMap_mk, levelMap_mk, levelMap_mk,
        Ideal.Quotient.eq, Ideal.Quotient.eq_zero_iff_mem, sub_eq_add_neg]
  rw [Nat.card_congr (hfib z)]
  have hcard : Nat.card (R[S] ⧸ valIdeal S w hw k) =
      Nat.card (R[S] ⧸ valIdeal S w hw j) * Nat.card {x // levelMap S w hw hjk x = 0} := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (((Equiv.sigmaFiberEquiv (levelMap S w hw hjk)).symm.trans
      (Equiv.sigmaCongrRight hfib)).trans (Equiv.sigmaEquivProd _ _))
  have hpos : 0 < Nat.card (R[S] ⧸ valIdeal S w hw j) := Nat.card_pos
  rw [card_valQuotient] at hpos
  rw [card_valQuotient, card_valQuotient] at hcard
  have hpow : Ideal.absNorm w.asIdeal ^ k =
      Ideal.absNorm w.asIdeal ^ j * Ideal.absNorm w.asIdeal ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  exact Nat.eq_of_mul_eq_mul_left hpos (hcard.symm.trans hpow)

/-- Level reduction: a sum at level `k` of a function that is locally constant at level `j`
is `q ^ (k - j)` times the sum at level `j`. -/
theorem unitSum_of_locallyConstant_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {F : K → ℂ}
    (hF : IsLocallyConstantAt w j F) :
    unitSum S w hw k F =
      ((Ideal.absNorm w.asIdeal ^ (k - j) : ℕ) : ℂ) * unitSum S w hw j F := by
  classical
  set π := levelMap S w hw hjk
  let A := {y : R[S] ⧸ valIdeal S w hw k // IsUnit y}
  let B := {z : R[S] ⧸ valIdeal S w hw j // IsUnit z}
  let φ : A → B := fun y => ⟨π y.1, (isUnit_levelMap_iff hj hjk y.1).mpr y.2⟩
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  have hterm (y : A) : F (residueLift y.1 : K) = F (residueLift (φ y).1 : K) := by
    have hy := valuation_residueLift (hj.trans hjk) y.2
    have hmk : Ideal.Quotient.mk (valIdeal S w hw j) (residueLift (φ y).1) =
        Ideal.Quotient.mk (valIdeal S w hw j) (residueLift y.1) := by
      rw [mk_residueLift, ← levelMap_mk hjk, mk_residueLift]
    rw [Ideal.Quotient.eq, mem_valIdeal] at hmk
    exact (hF _ _ hy hmk).symm
  have hfib (z : B) : Fintype.card {y // φ y = z} = Ideal.absNorm w.asIdeal ^ (k - j) := by
    rw [← Nat.card_eq_fintype_card, ← card_levelMap_fiber hjk z.1]
    refine Nat.card_congr
      { toFun := fun y => ⟨y.1.1, congrArg Subtype.val y.2⟩
        invFun := fun x => ⟨⟨x.1, (isUnit_levelMap_iff hj hjk x.1).mp (by rw [x.2]; exact z.2)⟩,
          Subtype.ext x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  unfold unitSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc ∑ y : A, F (residueLift y.1 : K) = ∑ y : A, F (residueLift (φ y).1 : K) :=
        Finset.sum_congr rfl fun y _ => hterm y
    _ = ∑ z : B, ∑ _y : {y // φ y = z}, F (residueLift z.1 : K) :=
        (Fintype.sum_fiberwise' φ fun z : B => F (residueLift z.1 : K)).symm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hfib z]

theorem card_units_level_one (hw : w ∉ S) :
    Nat.card {y : R[S] ⧸ valIdeal S w hw 1 // IsUnit y} = Ideal.absNorm w.asIdeal - 1 := by
  classical
  have hiff (y : R[S] ⧸ valIdeal S w hw 1) : IsUnit y ↔ ¬ y = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [isUnit_mk_iff le_rfl, Ideal.Quotient.eq_zero_iff_mem, mem_valIdeal]
    have hx := x.property w hw
    constructor
    · intro h h'
      rw [h] at h'
      exact absurd h' (not_le.mpr (exp_neg_lt_one le_rfl))
    · intro h
      refine le_antisymm hx (not_lt.mp fun hlt => h ?_)
      have := (lt_exp_iff_le_exp_sub_one (a := 0)).mp (by rwa [WithZero.exp_zero])
      simpa using this
  let _ : Fintype (R[S] ⧸ valIdeal S w hw 1) := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card,
    card_valQuotient, pow_one]

/-- The number of units modulo `valIdeal S w hw k` for `k ≥ 1`. -/
theorem unitSum_one {k : ℕ} (hk : 1 ≤ k) :
    unitSum S w hw k (fun _ => 1) =
      ((Ideal.absNorm w.asIdeal ^ k - Ideal.absNorm w.asIdeal ^ (k - 1) : ℕ) : ℂ) := by
  classical
  rw [unitSum_of_locallyConstant_le le_rfl hk (fun _ _ _ _ => rfl)]
  have h1 : unitSum S w hw 1 (fun _ => 1) = ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℂ) := by
    let _ : Fintype {y : R[S] ⧸ valIdeal S w hw 1 // IsUnit y} := Fintype.ofFinite _
    unfold unitSum
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, card_units_level_one]
  rw [h1, ← Nat.cast_mul, Nat.mul_sub_one, ← pow_succ, Nat.sub_add_cancel hk]

end Level

end Langlands.KazhdanPatterson.KPRankTwoGaussPrime
