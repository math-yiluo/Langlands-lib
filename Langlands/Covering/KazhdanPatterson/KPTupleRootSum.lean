import Langlands.Covering.KazhdanPatterson.KPTupleRootClasses
import Langlands.Covering.KazhdanPatterson.KPTameInducedStar
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform

/-! # The weighted character identity for tuple sums -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange InducedLift
open NormalizedTwoCocycle.Extension (sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r n k : ℕ}

/-- The character numerator with the relative discriminants removed. -/
def kpTupleNumerator (χ : Fin r → Fˣ →* ℂˣ) (d : Fin k → Fin r → Fˣ) : ℂ :=
  ∑ j, ∏ i, (χ i (d j i) : ℂ)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem kpTupleLeviSum_weight (χ : Fin r → Fˣ →* ℂˣ) (d : Fin k → Fin r → Fˣ) (m : ℕ)
    {x : GeneralLinear r F} (hx : IsRegularSemisimple x) (g : Fin k → GeneralLinear r F)
    (hg : ∀ j, (g j)⁻¹ * x * g j = diagonalUnits (d j ^ m)) :
    (kpWeylDiscriminantFactor x : ℂ) * kpTupleLeviSum χ d m = kpTupleNumerator χ d := by
  rw [kpTupleLeviSum, Finset.mul_sum, kpTupleNumerator]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : relativeDiscriminantWeight (singletons r) (singletonLevi F (d j ^ m)) =
      (kpWeylDiscriminantFactor x : ℂ)⁻¹ := by
    rw [relativeDiscriminantWeight, ← kp_weylDiscriminant_diagonal, Complex.ofReal_inv]
    change (kpWeylDiscriminantFactor (diagonalUnits (d j ^ m)) : ℂ)⁻¹ = _
    rw [← hg, kpWeylDiscriminantFactor_conj]
  rw [he, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hx).ne')]

variable [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin r → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  {a : GeneralLinear r F} (ha : IsRegularSemisimple a) (C : KPTupleRootClasses n k a)
  (s t : {x : GeneralLinear r F // x ^ n = a})

include hH hK ha C in
theorem KPTupleRootClasses.star_eq (j : Fin k) :
    kpTwistedStarMap hn K H c s.val = kpTwistedStarMap hn K H c t.val := by
  have hA (b : rootsOfUnity n F) : b ^ n = 1 := Subtype.ext b.property
  have hi (u) : Function.Injective (C.d u j ^ n) := by
    rw [← kp_isRegularSemisimple_diagonalUnits_iff, map_pow, ← C.conj, pow_conjugate, u.property]
    exact isRegularSemisimple_conj ha _
  let y := sectionMap (K.pointwiseMul (determinantTwist (r := r) H c)) (C.g j)
  apply mul_left_cancel (a := y⁻¹)
  apply mul_right_cancel (b := y)
  dsimp only [y]
  rw [← kpTwistedStarMap_conj, ← kpTwistedStarMap_conj, C.conj, C.conj,
    kpTwistedStarMap_diagonalUnits hn hζ hA K H c hH hK _ (hi s),
    kpTwistedStarMap_diagonalUnits hn hζ hA K H c hH hK _ (hi t), C.pow_eq s t j]

include ha hH hK in
/-- The sum of ordinary tuple values over the fibre agrees with the genuine
value after the respective Weyl and degree normalizations. -/
theorem KPTupleRootClasses.lift_sum (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hcop : Int.gcd (n : ℤ) ((r : ℤ) * (1 + 2 * c) - 1) = 1)
    (χ : Fin r → Fˣ →* ℂˣ) (hχ : ∀ i u v, u ^ n = v ^ n → χ i u = χ i v)
    (b : GeneralLinear r F → ℂ) (hb : ∀ u : {x : GeneralLinear r F // x ^ n = a}, b u.val = kpTupleLeviSum χ (C.d u) 1) :
    (kpWeylDiscriminantFactor a : ℂ) * ((n : ℂ) ^ r * kpTupleLeviSum χ (C.d s) n) =
      ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) *
        ∑ᶠ (x : GeneralLinear r F) (_ : x ^ n = a),
          (kpWeylDiscriminantFactor x : ℂ) * b x *
            (ε.val (kpTwistedStarLiftRatio hn K H c s.val x) : ℂ) := by
  classical
  have hc : kpCharacterLiftConstant F r n c = 1 := by
    simp [kpCharacterLiftConstant, kpLocalDegreeFactor, kpCenterDegree,
      show (r : ℤ) - 1 + 2 * r * c = (r : ℤ) * (1 + 2 * c) - 1 by ring, hcop, hn1]
  let T := {x : GeneralLinear r F // x ^ n = a}
  let : Fintype T := @Fintype.ofFinite _ (InducedLift.power_fibre (n := n) ha).1
  rw [hc, Complex.ofReal_one, inv_one, one_mul, InducedLift.root_sum (n := n) (a := a)
    (fun x => (kpWeylDiscriminantFactor x : ℂ) * b x *
      (ε.val (kpTwistedStarLiftRatio hn K H c s.val x) : ℂ)), mul_left_comm,
    kpTupleLeviSum_weight χ _ _ ha C.g (fun j => by
      rw [map_pow, ← C.conj, pow_conjugate, s.property])]
  have he (u : T) : (kpWeylDiscriminantFactor u.val : ℂ) * b u.val = kpTupleNumerator χ (C.d s) := by
    rw [hb u, kpTupleLeviSum_weight χ _ _ ((InducedLift.power_fibre (n := n) ha).2 _ u.property)
      C.g (fun j => by rw [pow_one, C.conj])]
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    rw [hχ i _ _ (show C.d u j i ^ n = C.d s j i ^ n from congrFun (C.pow_eq s u j) i)]
  simp only [he]
  cases isEmpty_or_nonempty (Fin k) with
  | inl h => simp [kpTupleNumerator]
  | inr h =>
    have hr (u : T) : kpTwistedStarLiftRatio hn K H c s.val u.val = 1 := by
      rw [kpTwistedStarLiftRatio, C.star_eq hn hζ K H c hH hK ha s u h.some, mul_inv_cancel]
      rfl
    simp only [hr, map_one, Units.val_one, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [C.card s h.some hζ, Nat.cast_pow]

end Langlands.KazhdanPatterson
