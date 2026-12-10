import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeUnitSums

/-! # Local factors of rank-two Gauss sums as functions on the field -/

noncomputable section

set_option autoImplicit false

open Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeFunctionalEquation
open Langlands.KTheory Langlands.ClassFieldTheory.Local ValuativeRel
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField nonZeroDivisors RestrictedProduct

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussPrime

open KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Pairing

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

local notation "P" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ

omit [NumberField K] [NeZero n] in
theorem rootsOfUnity_pow_eq_one (z : rootsOfUnity n K) : z ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n _).mp z.property)

theorem placePairing_swap (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    P v b a = (P v a b)⁻¹ := by
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply,
    WeilHilbertSymbol.kpNumberFieldPlacePairing_apply, SteinbergSymbol.swap]

theorem placePairing_pow_left (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    P v (a ^ n) b = 1 := by
  rw [placePairing_swap, map_pow, rootsOfUnity_pow_eq_one, inv_one]

/-- The pairing at a finite place of two field units. -/
def localPairing (v : FinitePlace K) (a b : Kˣ) : rootsOfUnity n K :=
  P (.inl v) (mapPlaceUnit (.inl v) a) (mapPlaceUnit (.inl v) b)

theorem localPairing_mul_left (v : FinitePlace K) (a b c : Kˣ) :
    localPairing hζ v (a * b) c = localPairing hζ v a c * localPairing hζ v b c := by
  unfold localPairing
  rw [map_mul, map_mul, MonoidHom.mul_apply]

theorem localPairing_mul_right (v : FinitePlace K) (a b c : Kˣ) :
    localPairing hζ v a (b * c) = localPairing hζ v a b * localPairing hζ v a c := by
  unfold localPairing
  rw [map_mul, map_mul]

theorem localPairing_pow_left (v : FinitePlace K) (a b : Kˣ) (k : ℕ) :
    localPairing hζ v (a ^ k) b = localPairing hζ v a b ^ k := by
  induction k with
  | zero =>
    unfold localPairing
    rw [pow_zero, pow_zero, map_one, map_one, MonoidHom.one_apply]
  | succ k ih => rw [pow_succ, localPairing_mul_left, ih, pow_succ]

theorem localPairing_pow_right (v : FinitePlace K) (a b : Kˣ) (k : ℕ) :
    localPairing hζ v a (b ^ k) = localPairing hζ v a b ^ k := by
  unfold localPairing
  rw [map_pow, map_pow]

theorem localPairing_zpow_right (v : FinitePlace K) (a b : Kˣ) (k : ℤ) :
    localPairing hζ v a (b ^ k) = localPairing hζ v a b ^ k := by
  unfold localPairing
  rw [map_zpow, map_zpow]

theorem localPairing_swap (v : FinitePlace K) (a b : Kˣ) :
    localPairing hζ v b a = (localPairing hζ v a b)⁻¹ :=
  placePairing_swap hζ _ _ _

theorem localPairing_pow_n (v : FinitePlace K) (a b : Kˣ) : localPairing hζ v a b ^ n = 1 :=
  rootsOfUnity_pow_eq_one _

theorem mapPlaceUnit_mem_finitePlaceUnits (v : FinitePlace K) {a : Kˣ}
    (ha : v.valuation K (a : K) = 1) :
    mapPlaceUnit (.inl v) a ∈ finitePlaceUnits v := by
  apply units_map_algebraMap_mem_finitePlaceUnits
  rw [NumberField.HeightOneSpectrum.adicAbv_def, ha, map_one, NNReal.coe_one]

theorem localPairing_of_valuation_eq_one (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) {a b : Kˣ}
    (ha : v.valuation K (a : K) = 1) (hb : v.valuation K (b : K) = 1) :
    localPairing hζ v a b = 1 := by
  unfold localPairing
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
  exact finitePlaceSteinbergSymbol_units v hζ hv
    (mapPlaceUnit_mem_finitePlaceUnits v hb) (mapPlaceUnit_mem_finitePlaceUnits v ha)

theorem localPairing_principalUnit_right (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (a b : Kˣ)
    (hb : v.valuation K ((b : K) - 1) < 1) : localPairing hζ v a b = 1 :=
  placePairing_principalUnit_right hζ v hv a b hb

/-- The pairing with a unit is unchanged by a principal-unit perturbation of the right
argument. -/
theorem localPairing_eq_of_sub_lt (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (a : Kˣ) {d e : Kˣ}
    (he : v.valuation K (e : K) = 1) (hde : v.valuation K ((d : K) - (e : K)) < 1) :
    localPairing hζ v a d = localPairing hζ v a e := by
  have he0 : (e : K) ≠ 0 := e.ne_zero
  have hquot : v.valuation K (((d / e : Kˣ) : K) - 1) < 1 := by
    rw [Units.val_div_eq_div_val, div_sub_one he0, map_div₀, he, div_one]
    exact hde
  have h := localPairing_principalUnit_right hζ v hv a (d / e) hquot
  rw [div_eq_mul_inv, localPairing_mul_right, mul_eq_one_iff_eq_inv] at h
  have h' : localPairing hζ v a e⁻¹ = (localPairing hζ v a e)⁻¹ := by
    rw [← zpow_neg_one, localPairing_zpow_right, zpow_neg_one]
  rw [h', inv_inv] at h
  exact h

omit [NeZero n] in
theorem mapPlaceUnit_isNthPower {S : Finset (FinitePlace K)} {u : Kˣ}
    (hu : u ∈ kpGaussLocallyNthPowers S n)
    (v : NumberFieldPlace K) (hv : Sum.elim (· ∈ S) (fun _ => True) v) :
    ∃ b : (placeCompletion K v)ˣ, b ^ n = mapPlaceUnit v u := by
  obtain ⟨hf, hi⟩ := Subgroup.mem_inf.mp hu
  rcases v with v | w
  · have hpow := Subgroup.mem_iInf.mp hf ⟨v, hv⟩
    change Units.map (algebraMap K (FiniteCompletion K v)).toMonoidHom u ∈
      unitsPow (FiniteCompletion K v) n at hpow
    obtain ⟨a, ha⟩ := mem_unitsPow.mp hpow
    let e := finitePlaceCompletionRingEquiv v
    refine ⟨Units.map e.symm.toMonoidHom a, ?_⟩
    change (Units.map e.symm.toMonoidHom a) ^ n =
      (mapPlaceUnit (.inl v) u : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ)
    rw [← map_pow (Units.map e.symm.toMonoidHom), ha]
    apply Units.ext
    apply e.injective
    change e (e.symm (algebraMap K (FiniteCompletion K v) (u : K))) =
      e (algebraMap K (placeCompletion K (.inl v)) (u : K))
    rw [RingEquiv.apply_symm_apply]
    exact (congrArg (fun A : Adeles K => A.2 v) (kpNumberFieldAdeleEquiv_diagonal (u : K))).symm
  · exact mem_unitsPow.mp (Subgroup.mem_iInf.mp hi w)

end Pairing

section Phase

variable {S : Finset (FinitePlace K)}

/-- The local additive factor `ψᵥ(-x)` at a finite place. -/
def phase (ψ : AddChar (Adeles K) Circle) (v : FinitePlace K) (x : K) : ℂ :=
  (ψ (finiteAdditiveInclusion K v (algebraMap K (FiniteCompletion K v) (-x))) : ℂ)

theorem phase_add (ψ : AddChar (Adeles K) Circle) (v : FinitePlace K) (x y : K) :
    phase ψ v (x + y) = phase ψ v x * phase ψ v y := by
  unfold phase
  rw [neg_add, map_add, map_add, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem phase_eq_one {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    {v : FinitePlace K} (hv : v ∉ S) {x : K} (hx : v.valuation K x ≤ 1) : phase ψ v x = 1 := by
  unfold phase
  rw [additive_eq_one_of_valuation_le_one hψ hv (by rwa [Valuation.map_neg]), Circle.coe_one]

theorem phase_eq_of_sub {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) {v : FinitePlace K} (hv : v ∉ S) {x y : K}
    (hxy : v.valuation K (x - y) ≤ 1) : phase ψ v x = phase ψ v y := by
  rw [show x = y + (x - y) by ring, phase_add, phase_eq_one hψ hv hxy, mul_one]

end Phase

section Term

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

/-- The factor `ε((c, d)ᵥ) ψᵥ(-X d / c)` of a Gauss sum term at a finite place, as a
function of `d ∈ K` (with value `ψᵥ(0) = 1` at `d = 0`). -/
def localTermFun (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle) (X : K)
    (c : Kˣ) (v : FinitePlace K) (d : K) : ℂ := by
  classical
  exact (if hd : d = 0 then 1 else ((ε (localPairing hζ v c (Units.mk0 d hd)) : ℂˣ) : ℂ)) *
    phase ψ v (X * d / c)

theorem localTerm_eq_localTermFun {S : Finset (FinitePlace K)} (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X c : R[S]) (hc : c ≠ 0) (v : FinitePlace K)
    (d : R[S]) :
    localTerm hζ ε ψ X c hc v d = localTermFun hζ ε ψ (X : K) (unitOf c hc) v (d : K) :=
  rfl

theorem localTermFun_of_ne_zero (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : K) (c : Kˣ) (v : FinitePlace K) {d : K} (hd : d ≠ 0) :
    localTermFun hζ ε ψ X c v d =
      ((ε (localPairing hζ v c (Units.mk0 d hd)) : ℂˣ) : ℂ) * phase ψ v (X * d / c) := by
  unfold localTermFun
  rw [dite_eq_right hd]

/-- Substitution `d ↦ a d` in the local factor. -/
theorem localTermFun_mul_arg (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : K) (c : Kˣ) (v : FinitePlace K) (a : Kˣ) {d : K} (hd : d ≠ 0) :
    localTermFun hζ ε ψ X c v ((a : K) * d) =
      ((ε (localPairing hζ v c a) : ℂˣ) : ℂ) * localTermFun hζ ε ψ (X * a) c v d := by
  have had : (a : K) * d ≠ 0 := mul_ne_zero a.ne_zero hd
  rw [localTermFun_of_ne_zero hζ ε ψ X c v had, localTermFun_of_ne_zero hζ ε ψ _ c v hd,
    show Units.mk0 ((a : K) * d) had = a * Units.mk0 d hd from Units.ext rfl,
    localPairing_mul_right, map_mul, Units.val_mul, mul_assoc, mul_assoc (X : K)]

/-- Splitting a factor `b` off the modulus. -/
theorem localTermFun_mul_modulus (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : K) (b c : Kˣ) (v : FinitePlace K) {d : K} (hd : d ≠ 0) :
    localTermFun hζ ε ψ X (b * c) v d =
      ((ε (localPairing hζ v b (Units.mk0 d hd)) : ℂˣ) : ℂ) *
        localTermFun hζ ε ψ (X / b) c v d := by
  rw [localTermFun_of_ne_zero hζ ε ψ X _ v hd, localTermFun_of_ne_zero hζ ε ψ _ c v hd,
    localPairing_mul_left, map_mul, Units.val_mul, mul_assoc]
  congr 3
  rw [Units.val_mul]
  field_simp

variable {S : Finset (FinitePlace K)}

/-- The local factor at a tame place outside `S` is locally constant at level `j ≥ 1` on the
units as soon as `X (d - e) / c` is integral for `d ≡ e` modulo level `j`. -/
theorem localTermFun_isLocallyConstantAt (ε : rootsOfUnity n K →* ℂˣ)
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : K)
    (c : Kˣ) {v : FinitePlace K} (hv : v ∉ S)
    (htame : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) {j : ℕ} (hj : 1 ≤ j)
    (hXc : v.valuation K X * WithZero.exp (-(j : ℤ)) ≤ v.valuation K (c : K)) :
    IsLocallyConstantAt v j (localTermFun hζ ε ψ X c v) := by
  intro d e he hde
  have hlt : v.valuation K (d - e) < 1 := hde.trans_lt (exp_neg_lt_one hj)
  have hd1 : v.valuation K d = 1 := by
    rw [(v.valuation K).map_eq_of_sub_lt (x := e) (y := d) (by rw [he]; exact hlt), he]
  have hd0 : d ≠ 0 := fun h => by rw [h, map_zero] at hd1; exact zero_ne_one hd1
  have he0 : e ≠ 0 := fun h => by rw [h, map_zero] at he; exact zero_ne_one he
  rw [localTermFun_of_ne_zero hζ ε ψ X c v hd0, localTermFun_of_ne_zero hζ ε ψ X c v he0,
    localPairing_eq_of_sub_lt hζ v htame c (d := Units.mk0 d hd0) (e := Units.mk0 e he0) he hlt]
  congr 1
  refine phase_eq_of_sub hψ hv ?_
  have hc0 : (c : K) ≠ 0 := c.ne_zero
  rw [show X * d / c - X * e / c = X * (d - e) / c by ring, map_div₀, map_mul]
  have hcpos : 0 < v.valuation K (c : K) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact hc0
  rw [div_le_one₀ hcpos]
  exact (mul_le_mul' le_rfl hde).trans hXc

end Term

end Langlands.KazhdanPatterson.KPRankTwoGaussPrime
