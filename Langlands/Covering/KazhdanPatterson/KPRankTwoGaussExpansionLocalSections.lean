import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalWeight

/-! # Values of the local test sections of the rank-two Whittaker calculation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)
open Langlands.ClassFieldTheory.Global (exponentMod unitsExponent unitsExponent_eq_one_iff)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))

section Tame

local notation "O" => kpNumberFieldIntegralRings (K := K)

omit [NeZero n] in
theorem inv_degree_mem (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n) :
    (n : placeCompletion K v)⁻¹ ∈ O v := by
  rcases v with v | v
  · let E := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
    have hv' : NumberField.HeightOneSpectrum.adicAbv K v (n : K) = 1 := hv
    apply (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr
    change ‖(n : E)⁻¹‖ ≤ 1
    rw [norm_inv, ← map_natCast (algebraMap K E) n,
      KTheory.norm_algebraMap_finitePlaceCompletion, hv', inv_one]
  · exact False.elim hv

omit [NeZero n] in
theorem upperTrans_mem_level (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n)
    {t : placeCompletion K v} (ht : t ∈ O v) :
    upperTrans (Multiplicative.ofAdd t) ∈
      adelicTameLinearLevel O (kpNumberFieldTamePlaces n) 2 v := by
  rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup]
  have hneg : -t ∈ O v := (O v).neg_mem ht
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [upperTrans_apply, coe_upper]
    fin_cases i <;> fin_cases j <;> simp [ht, (O v).one_mem, (O v).zero_mem]
  · rw [← map_inv, ← ofAdd_neg]
    change ((upperTrans (Multiplicative.ofAdd (-t)) : GeneralLinear 2 (placeCompletion K v)) :
      Matrix (Fin 2) (Fin 2) (placeCompletion K v)) i j ∈ O v
    rw [upperTrans_apply, coe_upper]
    fin_cases i <;> fin_cases j <;> simp [hneg, (O v).one_mem, (O v).zero_mem]

omit [NeZero n] in
theorem lowerTrans_mem_level (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n)
    {t : placeCompletion K v} (ht : t ∈ O v) :
    lowerTrans (Multiplicative.ofAdd t) ∈
      adelicTameLinearLevel O (kpNumberFieldTamePlaces n) 2 v := by
  rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup]
  have hneg : -t ∈ O v := (O v).neg_mem ht
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [lowerTrans_apply, coe_lower]
    fin_cases i <;> fin_cases j <;> simp [ht, (O v).one_mem, (O v).zero_mem]
  · rw [← map_inv, ← ofAdd_neg]
    change ((lowerTrans (Multiplicative.ofAdd (-t)) : GeneralLinear 2 (placeCompletion K v)) :
      Matrix (Fin 2) (Fin 2) (placeCompletion K v)) i j ∈ O v
    rw [lowerTrans_apply, coe_lower]
    fin_cases i <;> fin_cases j <;> simp [hneg, (O v).one_mem, (O v).zero_mem]

/-- The canonical upper unipotent lift at a place. -/
abbrev localUpper (v : NumberFieldPlace K) : Multiplicative (placeCompletion K v) →*
    (D.localCocycle v).Extension :=
  upperHom (D.localCocycle v) n (degree_ne_zero v) coefficient_pow

/-- The canonical lower unipotent lift at a place. -/
abbrev localLower (v : NumberFieldPlace K) : Multiplicative (placeCompletion K v) →*
    (D.localCocycle v).Extension :=
  lowerHom (D.localCocycle v) n (degree_ne_zero v) coefficient_pow

theorem localUpper_mem_liftedLevel (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n)
    {t : placeCompletion K v} (ht : t ∈ O v) :
    localUpper D v (Multiplicative.ofAdd t) ∈ D.liftedLevel v := by
  apply pow_mem
  rw [RestrictedProductCocycleData.mem_liftedLevel_iff]
  exact ⟨rfl, upperTrans_mem_level v hv ((O v).mul_mem (inv_degree_mem v hv) ht)⟩

theorem localLower_mem_liftedLevel (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n)
    {t : placeCompletion K v} (ht : t ∈ O v) :
    localLower D v (Multiplicative.ofAdd t) ∈ D.liftedLevel v := by
  apply pow_mem
  rw [RestrictedProductCocycleData.mem_liftedLevel_iff]
  exact ⟨rfl, lowerTrans_mem_level v hv ((O v).mul_mem (inv_degree_mem v hv) ht)⟩

theorem weylWord_mem_liftedLevel (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n)
    {a : (placeCompletion K v)ˣ} (ha : a ∈ (O v).toSubmonoid.units) :
    weylWord (D.localCocycle v) n a ∈ D.liftedLevel v := by
  rw [weylWord_def _ n (degree_ne_zero v) coefficient_pow]
  have h1 : (a : placeCompletion K v) ∈ O v := ha.1
  have h2 : -((a⁻¹ : (placeCompletion K v)ˣ) : placeCompletion K v) ∈ O v := (O v).neg_mem ha.2
  exact mul_mem (localUpper_mem_liftedLevel D v hv h1)
    (mul_mem (localLower_mem_liftedLevel D v hv h2)
      (localUpper_mem_liftedLevel D v hv h1))

omit [NeZero n] in
theorem units_mem_neg {v : NumberFieldPlace K} {a : (placeCompletion K v)ˣ}
    (ha : a ∈ (O v).toSubmonoid.units) : -a ∈ (O v).toSubmonoid.units := by
  have h2 : ((a⁻¹ : (placeCompletion K v)ˣ) : placeCompletion K v) ∈ O v := ha.2
  refine ⟨(O v).neg_mem ha.1, ?_⟩
  show ((((-a)⁻¹ : (placeCompletion K v)ˣ)) : placeCompletion K v) ∈ O v
  rw [inv_neg, Units.val_neg]
  exact (O v).neg_mem h2

omit [NeZero n] in
theorem one_mem_units (v : NumberFieldPlace K) :
    (1 : (placeCompletion K v)ˣ) ∈ (O v).toSubmonoid.units :=
  Subgroup.one_mem _

theorem coroot_mem_liftedLevel (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n)
    {a : (placeCompletion K v)ˣ} (ha : a ∈ (O v).toSubmonoid.units) :
    kpLocalCorootLift (D.localCocycle v) n fin2_zero_ne_one a ∈ D.liftedLevel v :=
  mul_mem (weylWord_mem_liftedLevel D v hv ha)
    (weylWord_mem_liftedLevel D v hv (units_mem_neg (one_mem_units v)))

theorem diagLift_mem_liftedLevel (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n)
    {a : (placeCompletion K v)ˣ} (ha : a ∈ (O v).toSubmonoid.units) :
    diagLift (D.localCocycle v) n a ∈ D.liftedLevel v :=
  mul_mem (weylWord_mem_liftedLevel D v hv (units_mem_neg ha))
    (weylWord_mem_liftedLevel D v hv (one_mem_units v))

omit [NeZero n] in
/-- Elements of the lifted level are the sections of their projections. -/
theorem eq_sectionMap_of_mem_liftedLevel {v : NumberFieldPlace K}
    {x : (D.localCocycle v).Extension} (hx : x ∈ D.liftedLevel v) :
    x = sectionMap (D.localCocycle v) x.right :=
  NormalizedTwoCocycle.Extension.ext ((RestrictedProductCocycleData.mem_liftedLevel_iff _ _ _).mp
    hx).1 rfl

omit [NeZero n] in
theorem eq_of_mem_liftedLevel {v : NumberFieldPlace K} {x y : (D.localCocycle v).Extension}
    (hx : x ∈ D.liftedLevel v) (hy : y ∈ D.liftedLevel v)
    (hxy : projection (D.localCocycle v) x = projection (D.localCocycle v) y) : x = y := by
  rw [eq_sectionMap_of_mem_liftedLevel D hx,
    eq_sectionMap_of_mem_liftedLevel D hy]
  exact congrArg _ hxy

end Tame

section Units

omit [NeZero n] in
/-- A unit of norm one at a finite place has valuation exponent zero. -/
theorem mem_exponentMod_ker_of_norm {v : FinitePlace K}
    (x : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ)
    (hx : ‖(x : (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖ = 1) :
    Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x ∈ (exponentMod v n).ker := by
  have hn : ‖((Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x :
      (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ = 1 := by
    rw [← hx]
    exact (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero (finitePlaceCompletionRingHom v)) x
  have h1 : unitsExponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x) = 1 :=
    (unitsExponent_eq_one_iff v _).mpr (Valued.toNormedField.norm_eq_one_iff.mp hn)
  rw [MonoidHom.mem_ker]
  change (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))) (unitsExponent v _) = 1
  rw [h1, map_one]

omit [NeZero n] in
theorem norm_eq_one_of_mem_units {v : FinitePlace K}
    {x : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ}
    (hx : x ∈ (kpNumberFieldIntegralRings (.inl v)).toSubmonoid.units) :
    ‖(x : (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖ = 1 := by
  have h1 : ‖(x : (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖ ≤ 1 :=
    (mem_kpNumberFieldIntegralRings_iff_norm v _).mp hx.1
  have h2 : ‖((x⁻¹ : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ) :
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖ ≤ 1 :=
    (mem_kpNumberFieldIntegralRings_iff_norm v _).mp hx.2
  rw [Units.val_inv_eq_inv_val, norm_inv] at h2
  exact le_antisymm h1 ((inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)).mp h2)

omit [NeZero n] in
theorem mem_exponentMod_ker_of_mem_units {v : FinitePlace K}
    {x : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ}
    (hx : x ∈ (kpNumberFieldIntegralRings (.inl v)).toSubmonoid.units) :
    Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x ∈ (exponentMod v n).ker :=
  mem_exponentMod_ker_of_norm x (norm_eq_one_of_mem_units hx)

omit [NeZero n] in
theorem diag_mem_level (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n)
    {t : Fin 2 → (placeCompletion K v)ˣ}
    (ht : ∀ i, t i ∈ (kpNumberFieldIntegralRings v).toSubmonoid.units) :
    diagonalMatrixUnits (placeCompletion K v) t ∈
      adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces n) 2 v := by
  rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h0 : ((t 0 : (placeCompletion K v)ˣ) : placeCompletion K v) ∈
        kpNumberFieldIntegralRings v := (ht 0).1
    have h1 : ((t 1 : (placeCompletion K v)ˣ) : placeCompletion K v) ∈
        kpNumberFieldIntegralRings v := (ht 1).1
    rw [coe_diag]
    fin_cases i <;> fin_cases j <;> simp [h0, h1, (kpNumberFieldIntegralRings v).zero_mem]
  · have h0 : ((t 0 : (placeCompletion K v)ˣ) : placeCompletion K v)⁻¹ ∈
        kpNumberFieldIntegralRings v := by
      rw [← Units.val_inv_eq_inv_val]; exact (ht 0).2
    have h1 : ((t 1 : (placeCompletion K v)ˣ) : placeCompletion K v)⁻¹ ∈
        kpNumberFieldIntegralRings v := by
      rw [← Units.val_inv_eq_inv_val]; exact (ht 1).2
    rw [← map_inv, coe_diag]
    fin_cases i <;> fin_cases j <;> simp [h0, h1, (kpNumberFieldIntegralRings v).zero_mem]

omit [NeZero n] in
theorem sectionMap_diag_mem_liftedLevel' (v : NumberFieldPlace K)
    (hv : v ∈ kpNumberFieldTamePlaces n) {t : Fin 2 → (placeCompletion K v)ˣ}
    (ht : ∀ i, t i ∈ (kpNumberFieldIntegralRings v).toSubmonoid.units) :
    sectionMap (D.localCocycle v) (diagonalMatrixUnits (placeCompletion K v) t) ∈
      D.liftedLevel v := by
  rw [RestrictedProductCocycleData.mem_liftedLevel_iff]
  exact ⟨rfl, diag_mem_level v hv ht⟩

end Units

variable (S : Finset (FinitePlace K)) (L : KPRankTwoWhittakerLevels D S)
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤
    borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ) (ε : rootsOfUnity n K →* ℂˣ)
  (F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)

local notation "ν" => kpRankTwoWhittakerLocalWeight D S hB ωStar
local notation "T" => kpRankTwoWhittakerLocalTorus D S

section Values

variable (hε : ∀ (a : rootsOfUnity n K)
      (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, h⟩ = ε a)
  (hFtorus : ∀ (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
      F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x * F (.inl v) g)

include hε hFtorus in
/-- The test sections are genuine. -/
theorem section_inl_mul (v : FinitePlace K) (a : rootsOfUnity n K)
    (g : (D.localCocycle (.inl v)).Extension) :
    F (.inl v) (inl _ a * g) = ε a * F (.inl v) g := by
  rw [hFtorus v _ g (inl_mem_localTorus D S _ a), weight_inl D S hB ωStar ε hε]

variable (hFright : ∀ v : FinitePlace K, IsRightInvariantUnder
    (KPRankTwoWhittakerLevels.localLevel D L v) (F (.inl v)))

omit [NeZero n] in
include hFright in
theorem section_mul_liftedLevel {v : FinitePlace K} (hv : v ∉ S)
    (g : (D.localCocycle (.inl v)).Extension) {k : (D.localCocycle (.inl v)).Extension}
    (hk : k ∈ D.liftedLevel (.inl v)) : F (.inl v) (g * k) = F (.inl v) g := by
  classical
  apply hFright v k _ g
  unfold KPRankTwoWhittakerLevels.localLevel
  rw [dite_eq_right hv]
  exact hk

include hFtorus in
/-- Outside `S` the section is the local weight on the local inducing torus. -/
theorem section_of_mem_torus (hF1 : ∀ v : FinitePlace K, v ∉ S → F (.inl v) 1 = 1)
    {v : FinitePlace K} (hv : v ∉ S) {m : (D.localCocycle (.inl v)).Extension}
    (hm : m ∈ T (.inl v)) : F (.inl v) m = ν (.inl v) m := by
  have h := hFtorus v m 1 hm
  rw [mul_one, hF1 v hv, mul_one] at h
  exact h

include hε hFtorus hFright in
/-- Outside `S` the section vanishes on the elements over the diagonal torus that commute with a
lifted integral element only up to a nontrivial central element. -/
theorem section_eq_zero_of_separating (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    (hεinj : Function.Injective ε) {v : FinitePlace K} (hv : v ∉ S)
    {m : (D.localCocycle (.inl v)).Extension}
    (hsep : ∃ k : (D.localCocycle (.inl v)).Extension, k ∈ D.liftedLevel (.inl v) ∧
      k ∈ T (.inl v) ∧ ∃ ζ : rootsOfUnity n K, ζ ≠ 1 ∧ ⁅m, k⁆ = inl _ ζ) :
    F (.inl v) m = 0 := by
  obtain ⟨k, hkL, hkT, ζ, hζ1, hcomm⟩ := hsep
  have hk1 : ν (.inl v) k = 1 :=
    weight_eq_one_of_mem_liftedLevel D S hB ωStar L hL hv hkL hkT
  have hmk : m * k = ⁅m, k⁆ * (k * m) := by
    rw [commutatorElement_def]; group
  have h := section_mul_liftedLevel D S L F hFright hv m hkL
  rw [hmk, hcomm, section_inl_mul D S hB ωStar ε F hε hFtorus,
    hFtorus v k m hkT, hk1, one_mul] at h
  have hε1 : (ε ζ : ℂ) ≠ 1 := by
    intro h1
    apply hζ1
    apply hεinj
    rw [map_one]
    exact Units.ext h1
  have : (F (.inl v) m) * ((ε ζ : ℂ) - 1) = 0 := by rw [mul_sub, mul_one, mul_comm, h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.mp h0) hε1

end Values

section Bruhat

variable (hε : ∀ (a : rootsOfUnity n K)
      (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, h⟩ = ε a)
  (hFtorus : ∀ (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
      F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x * F (.inl v) g)
  (hFright : ∀ v : FinitePlace K, IsRightInvariantUnder
    (KPRankTwoWhittakerLevels.localLevel D L v) (F (.inl v)))
  (u : ∀ v : FinitePlace K,
    Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
  (hu : ∀ v x, projection (D.localCocycle (.inl v)) (u v x) =
    transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
  (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
  (hw₀ : ∀ v, projection (D.localCocycle (.inl v)) (w₀ v) =
    GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
  (hFunip : ∀ v x g, F (.inl v) (u v x * g) = F (.inl v) g)

include hu hFright in
/-- Outside `S`, right translation by `w₀ u(y)` with `y` integral does not change the section. -/
theorem section_weyl_upper_of_integral {v : FinitePlace K} (hv : v ∉ S)
    (hw₀L : w₀ v ∈ D.liftedLevel (.inl v)) (m : (D.localCocycle (.inl v)).Extension)
    {y : placeCompletion K (.inl v)} (hy : y ∈ kpNumberFieldIntegralRings (.inl v)) :
    F (.inl v) (m * w₀ v * u v (Multiplicative.ofAdd y)) = F (.inl v) m := by
  have huL : u v (Multiplicative.ofAdd y) ∈ D.liftedLevel (.inl v) := by
    rw [eq_upperHom _ n (degree_ne_zero _) coefficient_pow (u v) (hu v)]
    exact localUpper_mem_liftedLevel D (.inl v) (L.tameAway v hv) hy
  rw [section_mul_liftedLevel D S L F hFright hv _ huL,
    section_mul_liftedLevel D S L F hFright hv _ hw₀L]

include hu hw₀ hFright hFunip in
/-- Outside `S`, for `z⁻¹` integral, `w₀ u(z)` can be replaced by `W(-z⁻¹) w₀`. -/
theorem section_weyl_upper_of_nonintegral {v : FinitePlace K} (hv : v ∉ S)
    {m : (D.localCocycle (.inl v)).Extension} {t : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hm : projection (D.localCocycle (.inl v)) m = diagonalMatrixUnits _ t)
    (z : (placeCompletion K (.inl v))ˣ)
    (hz : (((z⁻¹ : (placeCompletion K (.inl v))ˣ)) : placeCompletion K (.inl v)) ∈
      kpNumberFieldIntegralRings (.inl v)) :
    F (.inl v) (m * w₀ v * u v (Multiplicative.ofAdd (z : placeCompletion K (.inl v)))) =
      F (.inl v) (m * (weylWord (D.localCocycle (.inl v)) n (-z⁻¹) * w₀ v)) := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have hBr := weyl_mul_upper (D.localCocycle (.inl v)) n hn hA (u v) (hu v) (w₀ v) (hw₀ v) z
  have hlow : lowerLift (D.localCocycle (.inl v)) (u v) (w₀ v)
      (Multiplicative.ofAdd ((z⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v))) ∈
        D.liftedLevel (.inl v) := by
    rw [lowerLift_eq_lowerHom _ n hn hA (u v) (hu v) (w₀ v) (hw₀ v)]
    exact localLower_mem_liftedLevel D (.inl v) (L.tameAway v hv) hz
  have hconj := conj_upper (D.localCocycle (.inl v)) n hn hA (u v) (hu v) hm
    ((z⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v))
  set uz := u v (Multiplicative.ofAdd ((z⁻¹ : (placeCompletion K (.inl v))ˣ) :
    placeCompletion K (.inl v)))
  set W := weylWord (D.localCocycle (.inl v)) n (-z⁻¹)
  set lz := lowerLift (D.localCocycle (.inl v)) (u v) (w₀ v)
    (Multiplicative.ofAdd ((z⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)))
  calc F (.inl v) (m * w₀ v * u v (Multiplicative.ofAdd (z : placeCompletion K (.inl v))))
      = F (.inl v) ((m * uz * m⁻¹) * (m * (W * w₀ v)) * lz) := by
        rw [mul_assoc m, hBr]; group
    _ = F (.inl v) ((m * uz * m⁻¹) * (m * (W * w₀ v))) :=
        section_mul_liftedLevel D S L F hFright hv _ hlow
    _ = F (.inl v) (m * (W * w₀ v)) := by rw [hconj, hFunip]

include hε hFtorus hFright hu hw₀ in
/-- The unit shift: replacing `z` by `z b` with `b` a unit multiplies the value by the central
character of the commutator of `m` with the lift of `diag(b⁻¹, 1)`. -/
theorem section_weyl_shift (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    {v : FinitePlace K} (hv : v ∉ S) (hw₀L : w₀ v ∈ D.liftedLevel (.inl v))
    {m : (D.localCocycle (.inl v)).Extension} (z : (placeCompletion K (.inl v))ˣ)
    {b : (placeCompletion K (.inl v))ˣ}
    (hb : b ∈ (kpNumberFieldIntegralRings (.inl v)).toSubmonoid.units) {ζ : rootsOfUnity n K}
    (hζ : ⁅m, sectionMap (D.localCocycle (.inl v))
      (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = inl _ ζ) :
    F (.inl v) (m * (weylWord (D.localCocycle (.inl v)) n (-(z * b)⁻¹) * w₀ v)) =
      ε ζ * F (.inl v) (m * (weylWord (D.localCocycle (.inl v)) n (-z⁻¹) * w₀ v)) := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have htame := L.tameAway v hv
  set k := sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])
  have hbinv : b⁻¹ ∈ (kpNumberFieldIntegralRings (.inl v)).toSubmonoid.units := inv_mem hb
  have h1 : (1 : (placeCompletion K (.inl v))ˣ) ∈
      (kpNumberFieldIntegralRings (.inl v)).toSubmonoid.units := one_mem _
  have hkL : k ∈ D.liftedLevel (.inl v) :=
    sectionMap_diag_mem_liftedLevel' D (.inl v) htame (fun j => by fin_cases j; exacts [hbinv, h1])
  have hkT : k ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) := by
    refine (mem_localTorus_iff D S _ _).mpr ⟨![b⁻¹, 1], ?_, rfl⟩
    rw [mem_coordinates_inl_of_not_mem S hv]
    intro j
    fin_cases j
    · exact mem_exponentMod_ker_of_mem_units hbinv
    · exact mem_exponentMod_ker_of_mem_units h1
  have hk1 : kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) k = 1 :=
    weight_eq_one_of_mem_liftedLevel D S hB ωStar L hL hv hkL hkT
  have hconj := conj_weylWord (D.localCocycle (.inl v)) n hn hA (u v) (hu v) (w₀ v) (hw₀ v)
    (m := k) (t := ![b⁻¹, 1]) rfl (-z⁻¹)
  have hunit : (![b⁻¹, 1] 0 * -z⁻¹ * (![b⁻¹, 1] 1)⁻¹ : (placeCompletion K (.inl v))ˣ) =
      -(z * b)⁻¹ := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_one,
      mul_one, mul_inv_rev, mul_neg]
  rw [hunit] at hconj
  set W := weylWord (D.localCocycle (.inl v)) n (-z⁻¹)
  have hk'' : (w₀ v)⁻¹ * k⁻¹ * w₀ v ∈ D.liftedLevel (.inl v) :=
    mul_mem (mul_mem (inv_mem hw₀L) (inv_mem hkL)) hw₀L
  calc F (.inl v) (m * (weylWord (D.localCocycle (.inl v)) n (-(z * b)⁻¹) * w₀ v))
      = F (.inl v) ((m * k) * (W * w₀ v) * ((w₀ v)⁻¹ * k⁻¹ * w₀ v)) := by
        rw [← hconj]; group
    _ = F (.inl v) ((m * k) * (W * w₀ v)) := section_mul_liftedLevel D S L F hFright hv _ hk''
    _ = F (.inl v) (⁅m, k⁆ * (k * (m * (W * w₀ v)))) := by
        rw [commutatorElement_def]; group
    _ = ε ζ * F (.inl v) (m * (W * w₀ v)) := by
        rw [hζ, section_inl_mul D S hB ωStar ε F hε hFtorus, hFtorus v k _ hkT, hk1, one_mul]

end Bruhat

section Integrand

variable (u : ∀ v : FinitePlace K,
    Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
  (hu : ∀ v x, projection (D.localCocycle (.inl v)) (u v x) =
    transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
  (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)

include hu in
/-- The integrand of the local Jacquet integral: right translation by `h` over `diag(t₀, t₁)`
moves to the left as conjugation of the Weyl lift, and rescales the unipotent parameter. -/
theorem jacquet_integrand_eq {v : FinitePlace K} (η h : (D.localCocycle (.inl v)).Extension)
    {t : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hh : projection (D.localCocycle (.inl v)) h = diagonalMatrixUnits _ t)
    (x : placeCompletion K (.inl v)) :
    η * w₀ v * u v (Multiplicative.ofAdd x) * h =
      η * (w₀ v * h * (w₀ v)⁻¹) * w₀ v *
        u v (Multiplicative.ofAdd (x * (t 1 : placeCompletion K (.inl v)) *
          (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)))) := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have hhinv : projection (D.localCocycle (.inl v)) h⁻¹ = diagonalMatrixUnits _ t⁻¹ := by
    rw [map_inv, hh, map_inv]
  have hconj := conj_upper (D.localCocycle (.inl v)) n hn hA (u v) (hu v) hhinv x
  simp only [Pi.inv_apply, inv_inv] at hconj
  have hx : x * (t 1 : placeCompletion K (.inl v)) *
      (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) =
      (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) * x *
        (t 1 : placeCompletion K (.inl v)) := by ring
  rw [hx, ← hconj]
  group

end Integrand

section Support

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {σ : RationalGL K 2 →* D.cocycle.Extension}
  (U : letI := D.adelicTopology
    UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)

omit [NeZero n] in
/-- The entries of an element of a principal congruence subgroup. -/
theorem principalCongruence_entries {v : FinitePlace K}
    {I : Ideal (kpNumberFieldIntegralRings (K := K) (.inl v))}
    {k : GeneralLinear 2 (placeCompletion K (.inl v))}
    (hk : k ∈ kpRankTwoWhittakerPrincipalCongruence v I) :
    ∃ G : Matrix (Fin 2) (Fin 2) (kpNumberFieldIntegralRings (K := K) (.inl v)),
      (∀ i j, (k : Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) i j =
        (G i j : placeCompletion K (.inl v))) ∧
      ∀ i j, G i j - (1 : Matrix (Fin 2) (Fin 2) _) i j ∈ I := by
  obtain ⟨G, hG, rfl⟩ := Subgroup.mem_map.mp hk
  refine ⟨(G : Matrix (Fin 2) (Fin 2) _), fun i j => rfl, ?_⟩
  exact (Langlands.Conductor.mem_integralPrincipalCongruence 1 I G).mp hG

variable (L : KPRankTwoWhittakerLevels D S)
  (F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)
  (u : ∀ v : FinitePlace K,
    Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
  (hu : ∀ v x, projection (D.localCocycle (.inl v)) (u v x) =
    transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
  (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
  (hw₀ : ∀ v, projection (D.localCocycle (.inl v)) (w₀ v) =
    GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)

include hu hw₀ in
/-- At a place of `S`, if the section does not vanish at `m w₀ u(y)` with `m` over the diagonal
torus, then `y` lies in the level ideal and `m` lies in the local inducing torus. -/
theorem mem_ideal_and_torus_of_section_ne_zero {v : FinitePlace K} (hv : v ∈ S)
    (hsupp : ∀ g ∈ Function.support (F (.inl v)),
      ∃ t ∈ kpRankTwoWhittakerLocalTorus D S (.inl v),
        ∃ u' ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v),
          ∃ k ∈ KPRankTwoWhittakerLevels.localLevel D L v, g = t * u' * k * w₀ v)
    (hLpow : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ →
      ∃ a : placeCompletion K (.inl v), a ^ n = 1 + (x : placeCompletion K (.inl v)))
    (hunit : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ →
      IsUnit (1 + x))
    {m : (D.localCocycle (.inl v)).Extension} {t : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hm : projection (D.localCocycle (.inl v)) m = diagonalMatrixUnits _ t)
    (y : placeCompletion K (.inl v))
    (hne : F (.inl v) (m * w₀ v * u v (Multiplicative.ofAdd y)) ≠ 0) :
    (∃ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ ∧
      (x : placeCompletion K (.inl v)) = y) ∧ m ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) := by
  classical
  obtain ⟨t', ht', u', hu', k, hk, hg⟩ := hsupp _ hne
  obtain ⟨s', hs'coord, hs'⟩ := (mem_localTorus_iff D S _ t').mp ht'
  have hu'P := projection_of_mem_localUnipotent D U hu'
  set c : placeCompletion K (.inl v) :=
    ((projection (D.localCocycle (.inl v)) u' : GeneralLinear 2 (placeCompletion K (.inl v))) :
      Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1
  have hkR : k ∈ (L.splitAt ⟨v, hv⟩).range := by
    unfold KPRankTwoWhittakerLevels.localLevel at hk
    rw [dite_eq_left hv] at hk
    exact hk
  obtain ⟨xk, rfl⟩ := hkR
  have hkP := L.projection_splitAt ⟨v, hv⟩ xk
  obtain ⟨G, hGent, hGcong⟩ := principalCongruence_entries xk.property
  -- the matrix of the level element
  have hP := congrArg (projection (D.localCocycle (.inl v))) hg
  simp only [map_mul, hm, hw₀, hu, toAdd_ofAdd, hs', hu'P, hkP] at hP
  have hxk : (xk : GeneralLinear 2 (placeCompletion K (.inl v))) =
      (transvectionUnit fin2_zero_ne_one c)⁻¹ * (diagonalMatrixUnits _ s')⁻¹ *
        diagonalMatrixUnits _ t *
          (GeneralLinear.permutation 2 _ Fin.revPerm * transvectionUnit fin2_zero_ne_one y *
            (GeneralLinear.permutation 2 _ Fin.revPerm)⁻¹) := by
    calc (xk : GeneralLinear 2 (placeCompletion K (.inl v)))
        = (diagonalMatrixUnits _ s' * transvectionUnit fin2_zero_ne_one c)⁻¹ *
            (diagonalMatrixUnits _ s' * transvectionUnit fin2_zero_ne_one c *
              (xk : GeneralLinear 2 (placeCompletion K (.inl v))) *
                GeneralLinear.permutation 2 _ Fin.revPerm) *
            (GeneralLinear.permutation 2 _ Fin.revPerm)⁻¹ := by group
      _ = _ := by rw [← hP]; group
  rw [weyl_conj_upper, ← map_inv, upper_inv] at hxk
  have hmat := congrArg (fun g : GeneralLinear 2 (placeCompletion K (.inl v)) =>
    (g : Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v)))) hxk
  simp only [Units.val_mul, coe_upper, coe_diag, coe_lower, Pi.inv_apply,
    Matrix.mul_fin_two] at hmat
  have e11 := congrFun (congrFun hmat 1) 1
  have e10 := congrFun (congrFun hmat 1) 0
  have e01 := congrFun (congrFun hmat 0) 1
  have e00 := congrFun (congrFun hmat 0) 0
  simp only [hGent, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', mul_one, one_mul, mul_zero, zero_mul, add_zero,
    zero_add] at e11 e10 e01 e00
  have c11 := hGcong 1 1
  have c10 := hGcong 1 0
  have c01 := hGcong 0 1
  have c00 := hGcong 0 0
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), sub_zero] at c11 c10 c01 c00
  -- `G 1 1` is a unit
  have hG11 : IsUnit (G 1 1) := by
    have := hunit _ c11
    rwa [add_sub_cancel] at this
  obtain ⟨w11, hw11⟩ := hG11
  set x₁ : kpNumberFieldIntegralRings (K := K) (.inl v) := (w11⁻¹ : _) * G 1 0
  have hx₁I : x₁ ∈ L.idealAt ⟨v, hv⟩ := Ideal.mul_mem_left _ _ c10
  have hd0 : ((G 1 1 : kpNumberFieldIntegralRings (K := K) (.inl v)) :
      placeCompletion K (.inl v)) ≠ 0 := by
    rw [← hw11]
    intro h
    have := congrArg (fun z : kpNumberFieldIntegralRings (K := K) (.inl v) =>
      (z : placeCompletion K (.inl v))) w11.val_inv
    simp only [Subring.coe_mul, h, zero_mul, Subring.coe_one] at this
    exact zero_ne_one this
  have hx₁ : (x₁ : placeCompletion K (.inl v)) = y := by
    have hinv : ((w11⁻¹ : (kpNumberFieldIntegralRings (K := K) (.inl v))ˣ) :
        placeCompletion K (.inl v)) * (G 1 1 : placeCompletion K (.inl v)) = 1 := by
      rw [← hw11, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
    have hG10 : ((G 1 0 : kpNumberFieldIntegralRings (K := K) (.inl v)) :
        placeCompletion K (.inl v)) = (G 1 1 : placeCompletion K (.inl v)) * y := by
      rw [e10, e11]
    simp only [x₁, Subring.coe_mul]
    rw [hG10, ← mul_assoc, hinv, one_mul]
  refine ⟨⟨x₁, hx₁I, hx₁⟩, ?_⟩
  -- the first diagonal entry
  set aO : kpNumberFieldIntegralRings (K := K) (.inl v) := G 0 0 - G 0 1 * x₁
  have haI : aO - 1 ∈ L.idealAt ⟨v, hv⟩ := by
    have : aO - 1 = (G 0 0 - 1) - G 0 1 * x₁ := by simp only [aO]; ring
    rw [this]
    exact Ideal.sub_mem _ c00 (Ideal.mul_mem_left _ _ hx₁I)
  obtain ⟨α, hα⟩ := hLpow _ haI
  have haval : (aO : placeCompletion K (.inl v)) =
      ((s' 0)⁻¹ : (placeCompletion K (.inl v))ˣ) * (t 0 : placeCompletion K (.inl v)) := by
    simp only [aO, AddSubgroupClass.coe_sub, Subring.coe_mul, hx₁]
    rw [e00, e01]
    ring
  rw [AddSubgroupClass.coe_sub, Subring.coe_one, add_sub_cancel, haval] at hα
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at hα
    exact (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hα.symm
  obtain ⟨β, hβ⟩ := KPRankTwoWhittakerExtension.exists_pow_eq_of_mem_localPowers v (s' 0)
    ((mem_coordinates_inl_of_mem S hv s').mp hs'coord)
  obtain ⟨w, hw⟩ : ∃ w : (placeCompletion K (.inl v))ˣ, w = β * Units.mk0 α hα0 := ⟨_, rfl⟩
  have ht0 : w ^ n = t 0 := by
    apply Units.ext
    rw [hw, mul_pow, hβ, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hα,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  refine (mem_localTorus_iff D S _ m).mpr ⟨t, ?_, hm⟩
  rw [mem_coordinates_inl_of_mem S hv t]
  exact ⟨Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom w,
    by rw [powMonoidHom_apply]; exact (map_pow _ w n).symm.trans (congrArg _ ht0)⟩

open Classical in
include hu hw₀ in
/-- At a place of `S`, the value of the section at `m w₀ u(y)` with `m` over the diagonal torus
is the local weight of `m` when `y` lies in the level ideal and zero otherwise. -/
theorem section_weyl_upper_of_mem {v : FinitePlace K} (hv : v ∈ S)
    (hsupp : ∀ g ∈ Function.support (F (.inl v)),
      ∃ t ∈ kpRankTwoWhittakerLocalTorus D S (.inl v),
        ∃ u' ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v),
          ∃ k ∈ KPRankTwoWhittakerLevels.localLevel D L v, g = t * u' * k * w₀ v)
    (hLpow : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ →
      ∃ a : placeCompletion K (.inl v), a ^ n = 1 + (x : placeCompletion K (.inl v)))
    (hunit : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ →
      IsUnit (1 + x))
    (hFw₀ : F (.inl v) (w₀ v) = 1)
    (hKub : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ →
      u v (Multiplicative.ofAdd (x : placeCompletion K (.inl v))) ∈ (L.splitAt ⟨v, hv⟩).range)
    (hFtorus : ∀ (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
        F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x * F (.inl v) g)
    (hFright : IsRightInvariantUnder (KPRankTwoWhittakerLevels.localLevel D L v) (F (.inl v)))
    {m : (D.localCocycle (.inl v)).Extension} {t : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hm : projection (D.localCocycle (.inl v)) m = diagonalMatrixUnits _ t)
    (y : placeCompletion K (.inl v)) :
    F (.inl v) (m * w₀ v * u v (Multiplicative.ofAdd y)) =
      if ∃ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ ∧
          (x : placeCompletion K (.inl v)) = y then
        kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) m
      else 0 := by
  classical
  split_ifs with hy
  · obtain ⟨x, hxI, rfl⟩ := hy
    have hk : u v (Multiplicative.ofAdd (x : placeCompletion K (.inl v))) ∈
        KPRankTwoWhittakerLevels.localLevel D L v := by
      unfold KPRankTwoWhittakerLevels.localLevel
      rw [dite_eq_left hv]
      exact hKub x hxI
    rw [hFright _ hk]
    by_cases hmT : m ∈ kpRankTwoWhittakerLocalTorus D S (.inl v)
    · rw [hFtorus m (w₀ v) hmT, hFw₀, mul_one]
    · rw [weight_of_not_mem D S hB ωStar hmT]
      by_contra hne
      apply hmT
      refine (mem_ideal_and_torus_of_section_ne_zero D S U L F u hu w₀ hw₀ hv hsupp hLpow hunit
        hm 0 ?_).2
      rwa [ofAdd_zero, map_one, mul_one]
  · by_contra hne
    exact hy (mem_ideal_and_torus_of_section_ne_zero D S U L F u hu w₀ hw₀ hv hsupp hLpow hunit
      hm y hne).1

end Support

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
