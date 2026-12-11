import Langlands.BaseChange.Unitary.SimilitudeFieldCompletedCoordinates
import Langlands.BaseChange.Unitary.SimilitudeEtaleTopology

/-! # Topology and integrality of completed coordinates -/

noncomputable section

set_option autoImplicit false

open Filter Topology ValuativeRel
open scoped WithZero
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section CompletedField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

/-- The balls of the completed discrete valuation form a neighbourhood basis. -/
theorem frobeniusCompletion_hasBasis_nhds (x : FractionRing (Integers F)) :
    letI := frobeniusCompletionTopology F
    (𝓝 x).HasBasis (fun γ : ℤᵐ⁰ => γ ≠ 0)
      (fun γ => {y | frobeniusCompletionValuation F (y - x) < γ}) := by
  let := frobeniusCompletionValuativeRel F
  let := frobeniusCompletionTopology F
  have := frobeniusCompletion_isValuativeTopology F
  let v := frobeniusCompletionValuation F
  have : v.Compatible := Valuation.Compatible.ofValuation _
  have hv := frobeniusCompletionValuation_surjective F
  have hvlt (a b : FractionRing (Integers F)) :
      v a < v b ↔ valuation (FractionRing (Integers F)) a <
        valuation (FractionRing (Integers F)) b := by
    rw [← not_le, ← not_le, ← Valuation.Compatible.vle_iff_le (v := v),
      ← Valuation.Compatible.vle_iff_le (v := valuation (FractionRing (Integers F)))]
  refine (IsValuativeTopology.hasBasis_nhds' x).to_hasBasis ?_ ?_
  · intro γ hγ
    obtain ⟨a, ha⟩ := valuation_surjective γ
    have ha0 : a ≠ 0 := (valuation _).ne_zero_iff.mp (ha.symm ▸ hγ)
    refine ⟨v a, v.ne_zero_iff.mpr ha0, fun y hy => ?_⟩
    exact ha ▸ (hvlt (y - x) a).mp hy
  · intro γ hγ
    obtain ⟨a, ha⟩ := hv γ
    have ha0 : a ≠ 0 := v.ne_zero_iff.mp (ha.symm ▸ hγ)
    refine ⟨valuation _ a, (valuation _).ne_zero_iff.mpr ha0, fun y hy => ?_⟩
    exact ha ▸ (hvlt (y - x) a).mpr hy

/-- The open balls of the completed discrete valuation are open. -/
theorem frobeniusCompletion_isOpen_valuation_lt (γ : ℤᵐ⁰) :
    letI := frobeniusCompletionTopology F
    IsOpen {x : FractionRing (Integers F) | frobeniusCompletionValuation F x < γ} := by
  let := frobeniusCompletionTopology F
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hγ : γ ≠ 0 := (zero_le.trans_lt hx).ne'
  refine (frobeniusCompletion_hasBasis_nhds F x).mem_iff.mpr ⟨γ, hγ, fun y hy => ?_⟩
  change frobeniusCompletionValuation F y < γ
  rw [show y = (y - x) + x by ring]
  exact (frobeniusCompletionValuation F).map_add_lt hy hx

/-- An element of the completed field whose powers lie in a compact set is integral. -/
theorem frobeniusCompletionValuation_le_one_of_hasCompactPowers {z : FractionRing (Integers F)}
    (hz : @HasCompactPowers _ _ (frobeniusCompletionTopology F) z) :
    frobeniusCompletionValuation F z ≤ 1 := by
  let := frobeniusCompletionTopology F
  let v := frobeniusCompletionValuation F
  obtain ⟨K, hK, hzK⟩ := hz
  let U : ℕ → Set (FractionRing (Integers F)) := fun m => {x | v x < WithZero.exp (m : ℤ)}
  have hmono : Monotone U := fun a b hab x hx =>
    lt_of_lt_of_le hx (WithZero.exp_le_exp.mpr (by exact_mod_cast hab))
  have hcover : K ⊆ ⋃ m, U m := by
    intro x _
    rw [Set.mem_iUnion]
    by_cases hx : v x = 0
    · refine ⟨0, ?_⟩
      change v x < _
      rw [hx]
      exact WithZero.exp_pos
    · obtain ⟨m, hm⟩ := exists_nat_gt (WithZero.log (v x))
      refine ⟨m, ?_⟩
      change v x < _
      rw [← WithZero.exp_log hx, WithZero.exp_lt_exp]
      exact hm
  obtain ⟨M, hM⟩ := hK.elim_directed_cover U
    (fun m => frobeniusCompletion_isOpen_valuation_lt F _) hcover hmono.directed_le
  by_contra h
  push Not at h
  have h0 : v z ≠ 0 := (zero_lt_one.trans h).ne'
  have hlog : 0 < WithZero.log (v z) := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  have hzM : v (z ^ M) < WithZero.exp (M : ℤ) := hM (hzK M)
  rw [map_pow, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.exp_lt_exp,
    nsmul_eq_mul] at hzM
  have : (M : ℤ) * 1 ≤ M * WithZero.log (v z) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  omega

/-- An element of the completed field that is an integral multiple of every term of a sequence
tending to zero vanishes. -/
theorem frobeniusCompletion_eq_zero_of_tendsto {c : FractionRing (Integers F)}
    {a b : ℕ → FractionRing (Integers F)} (hab : ∀ m, c = a m * b m)
    (ha : ∀ m, frobeniusCompletionValuation F (a m) ≤ 1)
    (hb : letI := frobeniusCompletionTopology F; Tendsto b atTop (𝓝 0)) : c = 0 := by
  let := frobeniusCompletionTopology F
  let v := frobeniusCompletionValuation F
  by_contra hc
  have hc0 : v c ≠ 0 := v.ne_zero_iff.mpr hc
  have hs := (frobeniusCompletion_hasBasis_nhds F (0 : FractionRing (Integers F))).mem_of_mem hc0
  have hev : ∀ᶠ m in atTop, v (b m - 0) < v c := hb hs
  obtain ⟨m, hm⟩ := hev.exists
  rw [sub_zero] at hm
  have hle : v c ≤ v (b m) := by
    rw [hab m, map_mul]
    exact mul_le_of_le_one_left' (ha m)
  exact lt_irrefl _ (hle.trans_lt hm)

end CompletedField

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- The base field acting on the extended coefficients through the cyclic algebra. -/
@[instance_reducible]
def upperBaseAlgebra : Algebra F D.upper.M :=
  (D.upper.scalar.comp (algebraMap F D.extension.L)).toAlgebra

/-- The base field maps continuously to the extended coefficients. -/
theorem continuous_upperBaseScalar :
    Continuous (D.upper.scalar.comp (algebraMap F D.extension.L)) :=
  D.upper.scalar_closedEmbedding.continuous.comp
    (continuous_pi fun i => D.extension.continuous_componentAlgebraMap i)

/-- Scalar multiplication by the base field on the extended coefficients is continuous. -/
theorem continuousSMul_upper :
    letI := D.upperBaseAlgebra
    ContinuousSMul F D.upper.M := by
  let := D.upperBaseAlgebra
  refine ⟨?_⟩
  change Continuous fun p : F × D.upper.M =>
    D.upper.scalar (algebraMap F D.extension.L p.1) * p.2
  exact (D.continuous_upperBaseScalar.comp continuous_fst).mul continuous_snd

/-- The extended coefficients are finite-dimensional over the base field. -/
theorem finiteDimensional_upper :
    letI := D.upperBaseAlgebra
    FiniteDimensional F D.upper.M := by
  let := D.upperBaseAlgebra
  obtain ⟨α, hα⟩ := D.exists_coefficientConjugation_ne
  let φ : (D.extension.L × D.extension.L) →ₗ[F] D.upper.M :=
    { toFun := fun p => D.upper.scalar p.1 + D.upper.scalar p.2 * D.coefficientExtend α
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring
      map_smul' := fun a p => by
        change D.upper.scalar (a • p).1 + D.upper.scalar (a • p).2 * D.coefficientExtend α =
          D.upper.scalar (algebraMap F D.extension.L a) *
            (D.upper.scalar p.1 + D.upper.scalar p.2 * D.coefficientExtend α)
        rw [Prod.smul_fst, Prod.smul_snd, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
        ring }
  refine Module.Finite.of_surjective φ fun y => ?_
  obtain ⟨x₀, x₁, hy⟩ := D.exists_upper_decomposition α hα y
  exact ⟨(x₀, x₁), hy.symm⟩

namespace FieldCompletedCoordinates

variable {D} (P : D.FieldCompletedCoordinates)

/-- The completed coordinates together with the coordinates of the conjugate. -/
def pairMap :
    D.upper.M →+* (Fin (P.k + 1) → FractionRing (Integers F) × FractionRing (Integers F)) :=
  RingHom.pi fun r =>
    (P.coord r).prod ((P.coord r).comp D.upper.unitary.coefficientConjugation.toRingHom)

@[simp] theorem pairMap_apply (y : D.upper.M) (r : Fin (P.k + 1)) :
    P.pairMap y r = (P.coord r y, P.coord r (D.upper.unitary.coefficientConjugation y)) := rfl

theorem pairMap_injective : Function.Injective P.pairMap := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  exact P.eq_zero y fun r =>
    ⟨congrArg Prod.fst (congrFun hy r), congrArg Prod.snd (congrFun hy r)⟩

theorem pairMap_baseScalar (a : F) :
    P.pairMap (D.upper.scalar (algebraMap F D.extension.L a)) =
      fun _ => (completedBaseFieldMap F a, completedBaseFieldMap F a) := by
  funext r
  rw [pairMap_apply, D.upper_conj_scalar, P.coord_baseScalar]

/-- The completed coordinates together with those of the conjugate form a closed embedding. -/
theorem isClosedEmbedding_pairMap [IsDomain (Integers F)]
    [IsDiscreteValuationRing (Integers F)] :
    letI := frobeniusCompletionTopology F
    IsClosedEmbedding P.pairMap := by
  let := frobeniusCompletionValuativeRel F
  let := frobeniusCompletionTopology F
  have := frobeniusCompletion_isValuativeTopology F
  let : NontriviallyNormedField F := localNormedField F
  have : CompleteSpace F := localNormedField_complete F
  let := D.upperBaseAlgebra
  let : Algebra F (FractionRing (Integers F)) := (completedBaseFieldMap F).toAlgebra
  have : FiniteDimensional F D.upper.M := D.finiteDimensional_upper
  have : ContinuousSMul F D.upper.M := D.continuousSMul_upper
  have : ContinuousSMul F (FractionRing (Integers F)) := by
    refine ⟨?_⟩
    change Continuous fun p : F × FractionRing (Integers F) => completedBaseFieldMap F p.1 * p.2
    exact ((isEmbedding_completedBaseFieldMap F).continuous.comp continuous_fst).mul
      continuous_snd
  have (w : D.upper.unitary.W) : T2Space (D.upper.unitary.B w) :=
    (D.upper.unitary.localData w).fieldT2
  let f : D.upper.M →ₗ[F]
      (Fin (P.k + 1) → FractionRing (Integers F) × FractionRing (Integers F)) :=
    { toFun := P.pairMap
      map_add' := map_add P.pairMap
      map_smul' := fun a y => by
        rw [Algebra.smul_def, map_mul]
        change P.pairMap (D.upper.scalar (algebraMap F D.extension.L a)) * _ = _
        rw [P.pairMap_baseScalar]
        rfl }
  exact LinearMap.isClosedEmbedding_of_injective (f := f)
    (LinearMap.ker_eq_bot.mpr P.pairMap_injective)

theorem continuous_coord [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    (r : Fin (P.k + 1)) :
    letI := frobeniusCompletionTopology F
    Continuous (P.coord r) := by
  let := frobeniusCompletionTopology F
  exact continuous_fst.comp ((continuous_apply r).comp P.isClosedEmbedding_pairMap.continuous)

theorem continuous_coord_conj [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    (r : Fin (P.k + 1)) :
    letI := frobeniusCompletionTopology F
    Continuous ((P.coord r).comp D.upper.unitary.coefficientConjugation.toRingHom) := by
  let := frobeniusCompletionTopology F
  exact continuous_snd.comp ((continuous_apply r).comp P.isClosedEmbedding_pairMap.continuous)

/-- An extended coefficient is integral in every component exactly when all its completed
coordinates and those of its conjugate are integral. -/
theorem forall_mem_integers_iff [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    (y : D.upper.M) :
    (∀ w, y w ∈ (D.upper.unitary.localData w).Integers) ↔
      ∀ r, P.coord r y ∈ Set.range (algebraMap (Integers F) (FractionRing (Integers F))) ∧
        P.coord r (D.upper.unitary.coefficientConjugation y) ∈
          Set.range (algebraMap (Integers F) (FractionRing (Integers F))) := by
  let := frobeniusCompletionTopology F
  constructor
  · intro hy r
    have hy' : HasCompactPowers y := (HasCompactPowers.pi_iff y).mpr fun w =>
      (HasCompactPowers.iff_mem_integers (D.upper.unitary.localData w) (y w)).mpr (hy w)
    have hp := (HasCompactPowers.pi_iff _).mp
      (hy'.map P.pairMap.toMonoidHom P.isClosedEmbedding_pairMap.continuous) r
    have hp' := (HasCompactPowers.prod_iff _).mp hp
    exact ⟨(frobeniusCompletionValuation_le_one F _).mp
        (frobeniusCompletionValuation_le_one_of_hasCompactPowers F hp'.1),
      (frobeniusCompletionValuation_le_one F _).mp
        (frobeniusCompletionValuation_le_one_of_hasCompactPowers F hp'.2)⟩
  · intro h w
    by_contra hw
    classical
    have hv : 1 < valuation (D.upper.unitary.B w) (y w) := by
      rw [← not_le]
      exact hw
    have hy0 : y w ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv
      exact not_lt_of_ge zero_le hv
    have hu : valuation (D.upper.unitary.B w) (y w)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hv
    have ht := (valuation_lt_one_iff_tendsto_pow _).mp hu
    let e : D.upper.M := Pi.single w 1
    have he (m : ℕ) : y ^ m * Pi.single w ((y w)⁻¹ ^ m) = e := by
      funext w'
      by_cases hw' : w' = w
      · subst hw'
        simp only [e, Pi.mul_apply, Pi.pow_apply, Pi.single_eq_same, ← mul_pow,
          mul_inv_cancel₀ hy0, one_pow]
      · simp only [e, Pi.mul_apply, Pi.single_eq_of_ne hw', mul_zero]
    have hz : Tendsto (fun m : ℕ => (Pi.single w ((y w)⁻¹ ^ m) : D.upper.M)) atTop (𝓝 0) := by
      have := ((continuous_single w).tendsto (0 : D.upper.unitary.B w)).comp ht
      simpa [Function.comp_def] using this
    have key (φ : D.upper.M →+* FractionRing (Integers F)) (hφ : Continuous φ)
        (hφy : φ y ∈ Set.range (algebraMap (Integers F) (FractionRing (Integers F)))) :
        φ e = 0 := by
      have hle := (frobeniusCompletionValuation_le_one F _).mpr hφy
      refine frobeniusCompletion_eq_zero_of_tendsto F (a := fun m => φ y ^ m)
        (b := fun m => φ (Pi.single w ((y w)⁻¹ ^ m))) (fun m => ?_) (fun m => ?_) ?_
      · rw [← map_pow, ← map_mul, he m]
      · rw [map_pow]
        exact pow_le_one' hle m
      · simpa [Function.comp_def] using (hφ.tendsto 0).comp hz
    have he0 := P.eq_zero e fun r =>
      ⟨key (P.coord r) (P.continuous_coord r) (h r).1,
        key _ (P.continuous_coord_conj r) (h r).2⟩
    have := congrFun he0 w
    simp [e] at this

end FieldCompletedCoordinates

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
