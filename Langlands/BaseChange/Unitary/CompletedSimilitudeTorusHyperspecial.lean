import Langlands.BaseChange.Unitary.CompletedSimilitudeTorusLevel
import Langlands.BaseChange.Unitary.SimilitudeFieldCompletedTopology

/-! # The completed torus level on the base and upper hyperspecial tori -/

open Filter Topology ValuativeRel Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

local notation "Kc" => FractionRing (Integers F)
local notation "v" => frobeniusCompletionValuation F

private local instance : TopologicalSpace Kc := frobeniusCompletionTopology F

namespace QuadraticEvaluationFamily

variable {S I : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}

set_option maxHeartbeats 800000 in
private theorem coefficients_integral_iff
    (E : QuadraticEvaluationFamily (K := Kc) (I := I) C)
    (hE : @IsEmbedding C.M (I → Kc × Kc) _ _ (fun y i => E.pair i y)) (y : C.M) :
    (∀ w, y w ∈ (C.unitary.localData w).Integers) ↔
      ∀ i, v (E.coordinate i y) ≤ 1 ∧
        v (E.coordinate i (C.unitary.coefficientConjugation y)) ≤ 1 := by
  have hc (i : I) : Continuous (E.pair i) :=
    (continuous_apply i).comp hE.continuous
  constructor
  · intro hy i
    have hy' : HasCompactPowers y := (HasCompactPowers.pi_iff y).mpr fun w =>
      (HasCompactPowers.iff_mem_integers (C.unitary.localData w) (y w)).mpr (hy w)
    have hp := (HasCompactPowers.prod_iff _).mp (hy'.map (E.pair i).toMonoidHom (hc i))
    exact ⟨frobeniusCompletionValuation_le_one_of_hasCompactPowers F hp.1,
      frobeniusCompletionValuation_le_one_of_hasCompactPowers F hp.2⟩
  · intro h w
    by_contra hw
    classical
    have hv : 1 < valuation (C.unitary.B w) (y w) := lt_of_not_ge hw
    have hy0 : y w ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv
      exact (not_lt_of_ge zero_le) hv
    have hu : valuation (C.unitary.B w) ((y w)⁻¹) < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hv
    have ht := (valuation_lt_one_iff_tendsto_pow _).mp hu
    let e : C.M := Pi.single w 1
    have he (m : ℕ) : y ^ m * Pi.single w ((y w)⁻¹ ^ m) = e := by
      funext w'
      by_cases hw' : w' = w
      · subst w'
        simp only [e, Pi.mul_apply, Pi.pow_apply, Pi.single_eq_same, ← mul_pow,
          mul_inv_cancel₀ hy0, one_pow]
      · simp only [e, Pi.mul_apply, Pi.single_eq_of_ne hw', mul_zero]
    have hz : Tendsto (fun m : ℕ => (Pi.single w ((y w)⁻¹ ^ m) : C.M)) atTop (𝓝 0) := by
      have := ((continuous_single w).tendsto (0 : C.unitary.B w)).comp ht
      simpa [Function.comp_def] using this
    have hzero (f : C.M →+* Kc) (hf : Continuous f) (hyf : v (f y) ≤ 1) :
        f e = 0 := by
      refine frobeniusCompletion_eq_zero_of_tendsto F (a := fun m => f y ^ m)
        (b := fun m => f (Pi.single w ((y w)⁻¹ ^ m))) (fun m => ?_) (fun m => ?_) ?_
      · rw [← map_pow, ← map_mul, he m]
      · rw [map_pow]
        exact pow_le_one' hyf m
      · simpa [Function.comp_def] using (hf.tendsto 0).comp hz
    have he0 : e = 0 := hE.injective (funext fun i => Prod.ext
      ((hzero (E.coordinate i) (continuous_fst.comp (hc i)) (h i).1).trans (map_zero _).symm)
      ((hzero ((E.coordinate i).comp C.unitary.coefficientConjugation.toRingHom)
        (continuous_snd.comp (hc i)) (h i).2).trans (map_zero _).symm))
    have := congrFun he0 w
    simp [e] at this

private theorem torus_matrix_mem_order_iff (x : C.T) :
    (C.matrixUnit x.val : C.unitary.R) ∈ C.unitary.order ↔
      ∀ k w, (C.torusDiagonal x k : C.M) w ∈ (C.unitary.localData w).Integers := by
  rw [← C.diagonalUnits_torusDiagonal x]
  constructor
  · intro h k w
    have hk := h w k k
    rwa [C.diagonalUnits_apply, Matrix.diagonal_apply_eq] at hk
  · intro h w i j
    rw [C.diagonalUnits_apply]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact h i w
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact zero_mem _

private theorem valuation_multiplier
    (E : QuadraticEvaluationFamily (K := Kc) (I := I) C) (x : C.T) (i : I) (k : Fin n) :
    v (E.coordinate i (C.torusDiagonal x k : C.M)) *
        v (E.coordinate i (C.unitary.coefficientConjugation (C.torusDiagonal x k.rev : C.M))) =
      v ((E.evalTorus x i).2 : Kc) := by
  rw [← map_mul, ← map_mul, C.torusDiagonal_mul_conj, E.map_scalar]
  rfl

private theorem valuation_unit_eq_one_iff (u : Kcˣ) :
    v (u : Kc) = 1 ↔ v (u : Kc) ≤ 1 ∧ v ((u⁻¹ : Kcˣ) : Kc) ≤ 1 := by
  rw [Units.val_inv_eq_inv_val, map_inv₀,
    inv_le_one₀ (lt_of_le_of_ne zero_le (((frobeniusCompletionValuation F).ne_zero_iff.mpr
      u.ne_zero).symm)), le_antisymm_iff]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

set_option maxHeartbeats 800000 in
/-- In paired completed coordinates, the hyperspecial torus has unit valuation in the
diagonal entries and the multiplier. -/
theorem evalTorus_valuation_one_iff
    (E : QuadraticEvaluationFamily (K := Kc) (I := I) C)
    (hE : @IsEmbedding C.M (I → Kc × Kc) _ _ (fun y i => E.pair i y)) (x : C.T) :
    (∀ i, (∀ k, v ((E.evalTorus x i).1 k : Kc) = 1) ∧ v ((E.evalTorus x i).2 : Kc) = 1) ↔
      x.val ∈ C.K.subgroup := by
  have hK : x.val ∈ C.K.subgroup ↔
      (C.matrixUnit x.val : C.unitary.R) ∈ C.unitary.order ∧
        (C.matrixUnit (x⁻¹ : C.T).val : C.unitary.R) ∈ C.unitary.order := by
    change (C.matrixUnit x.val : C.unitary.R) ∈ C.unitary.order ∧
      ((C.matrixUnit x.val)⁻¹ : C.H).val ∈ C.unitary.order ↔
      (C.matrixUnit x.val : C.unitary.R) ∈ C.unitary.order ∧
      (C.matrixUnit x.val⁻¹ : C.unitary.R) ∈ C.unitary.order
    rw [map_inv]
  have hentries (t : C.T) :
      (C.matrixUnit t.val : C.unitary.R) ∈ C.unitary.order ↔
        ∀ k i, v ((E.evalTorus t i).1 k : Kc) ≤ 1 ∧
          v (E.coordinate i (C.unitary.coefficientConjugation (C.torusDiagonal t k : C.M))) ≤ 1 := by
    rw [torus_matrix_mem_order_iff]
    exact forall_congr' fun k => E.coefficients_integral_iff hE _
  have hinv (i : I) : E.evalTorus x⁻¹ i = (E.evalTorus x i)⁻¹ := by
    rw [map_inv]
    rfl
  rw [hK, hentries x, hentries x⁻¹]
  constructor
  · intro h
    have hback (t : C.T)
        (ht : ∀ i, (∀ k, v ((E.evalTorus t i).1 k : Kc) = 1) ∧
          v ((E.evalTorus t i).2 : Kc) = 1) :
        ∀ k i, v ((E.evalTorus t i).1 k : Kc) ≤ 1 ∧
          v (E.coordinate i (C.unitary.coefficientConjugation (C.torusDiagonal t k : C.M))) ≤ 1 := by
      intro k i
      have hm := E.valuation_multiplier t i k.rev
      rw [Fin.rev_rev] at hm
      change v ((E.evalTorus t i).1 k.rev : Kc) *
        v (E.coordinate i (C.unitary.coefficientConjugation (C.torusDiagonal t k : C.M))) =
          v ((E.evalTorus t i).2 : Kc) at hm
      rw [(ht i).1 k.rev, one_mul, (ht i).2] at hm
      exact ⟨((ht i).1 k).le, hm.le⟩
    refine ⟨hback x h, hback x⁻¹ (fun i => ?_)⟩
    rw [hinv]
    refine ⟨fun k => ?_, ?_⟩
    · change v ((((E.evalTorus x i).1 k)⁻¹ : Kcˣ) : Kc) = 1
      rw [Units.val_inv_eq_inv_val, map_inv₀, (h i).1 k, inv_one]
    · change v ((((E.evalTorus x i).2)⁻¹ : Kcˣ) : Kc) = 1
      rw [Units.val_inv_eq_inv_val, map_inv₀, (h i).2, inv_one]
  · intro h i
    let k₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hmult (t : C.T) (ht : ∀ k i, v ((E.evalTorus t i).1 k : Kc) ≤ 1 ∧
        v (E.coordinate i (C.unitary.coefficientConjugation (C.torusDiagonal t k : C.M))) ≤ 1) :
        v ((E.evalTorus t i).2 : Kc) ≤ 1 := by
      rw [← E.valuation_multiplier t i k₀]
      exact (mul_le_of_le_one_left zero_le (ht k₀ i).1).trans (ht k₀.rev i).2
    refine ⟨fun k => (valuation_unit_eq_one_iff (F := F) _).mpr ⟨(h.1 k i).1, ?_⟩,
      (valuation_unit_eq_one_iff (F := F) _).mpr ⟨hmult x h.1, ?_⟩⟩
    · have h' := (h.2 k i).1
      rw [hinv] at h'
      exact h'
    · have h' := hmult x⁻¹ h.2
      rw [hinv] at h'
      exact h'

end QuadraticEvaluationFamily

namespace CompletedQuadraticCoefficientChart

variable [CharZero F] {n : ℕ}
  (D : UnramifiedSimilitudeDatum F n) (P : CompletedUnramifiedFieldChart F F)
  (Q : CompletedQuadraticCoefficientChart D.base P)
  (A : CompletedScalarCycle D.extension D.generator D.degree)

/-- The integral torus level for the arithmetic cycle of an unramified datum. -/
def completedLevel : KottwitzLevel
    (Fin (A.cycle.lengthPred + 1) → (Fin n → Kcˣ) × Kcˣ) :=
  completedTorusLevel F n A.cycle.lengthPred A.cycle.fieldDegree D.degree
    A.cycle.degree_eq A.cycle.cyclic.pos Q.exchanges

variable [NeZero n]

/-- The torus inclusion identifies the base hyperspecial level with the integral range. -/
theorem evalBaseTorus_mem_integral_iff (x : D.base.T) :
    Q.evalBaseTorus D P A x ∈ (Q.completedLevel D P A).KL ↔
      x.val ∈ D.base.K.subgroup := by
  change Q.evalBaseTorus D P A x ∈ (completedTorusIntegralMap F).range ↔ _
  rw [mem_range_completedTorusIntegralMap,
    ← (Q.baseEvaluations D P).evalTorus_valuation_one_iff (Q.isEmbedding_baseEvaluations D P)]
  exact ⟨fun h i => by cases i; exact h 0, fun h _ => h ()⟩

/-- The torus inclusion identifies the upper hyperspecial level with the integral range. -/
theorem evalUpperTorus_mem_integral_iff (x : D.upper.T) :
    (Q.upperEvaluations D P A).evalTorus x ∈ (Q.completedLevel D P A).KL ↔
      x.val ∈ D.upper.K.subgroup := by
  change (Q.upperEvaluations D P A).evalTorus x ∈ (completedTorusIntegralMap F).range ↔ _
  rw [mem_range_completedTorusIntegralMap]
  exact (Q.upperEvaluations D P A).evalTorus_valuation_one_iff
    (Q.isEmbedding_upperEvaluations D P A) x

end CompletedQuadraticCoefficientChart

end Langlands.BaseChange.Unitary
