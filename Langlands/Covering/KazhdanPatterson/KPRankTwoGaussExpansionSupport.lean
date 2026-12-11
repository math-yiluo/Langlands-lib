import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionGoodPlaces

/-! # The support of the local pieces and the rational points of the inducing torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit)
open Langlands.ClassFieldTheory.Global (exponentMod unitsExponent valued_units)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

section Exponent

variable {K : Type u} [Field K] [NumberField K]

/-- The valuation exponent of a unit of the completion in terms of its order. -/
theorem toAdd_unitsExponent_eq (v : FinitePlace K)
    (x : (placeCompletion K (.inl v))ˣ) {m : ℤ}
    (hm : FML.ord (placeCompletion K (.inl v)) (x : placeCompletion K (.inl v)) =
      ((m : ℤ) : WithTop ℤ)) :
    Multiplicative.toAdd (unitsExponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x))
      = -m := by
  set y := Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x
  have hq1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := one_lt_absNorm v
  have h1 : ‖(y : v.adicCompletion K)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-m) := by
    have hiso : ‖(y : v.adicCompletion K)‖ =
        ‖(id (x : placeCompletion K (.inl v)) : (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖ :=
      (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
        (map_zero (finitePlaceCompletionRingHom v)) (x : placeCompletion K (.inl v))
    rw [hiso]
    exact norm_of_ord_eq v hm
  have hy0 : Valued.v (y : v.adicCompletion K) ≠ 0 := (map_ne_zero _).mpr y.ne_zero
  have h2 : ‖(y : v.adicCompletion K)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^
      Multiplicative.toAdd (unitsExponent v y) := by
    rw [NumberField.FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hy0,
      NNReal.coe_zpow, NNReal.coe_natCast, valued_units, WithZero.log_exp]
  rw [h1] at h2
  exact (zpow_right_injective₀ (zero_lt_one.trans hq1) hq1.ne' h2).symm

/-- A unit of the completion of order `m` lies in the kernel of the exponent modulo `n` exactly
when `n` divides `m`. -/
theorem mem_exponentMod_ker_iff (n : ℕ) (v : FinitePlace K)
    (x : (placeCompletion K (.inl v))ˣ) {m : ℤ}
    (hm : FML.ord (placeCompletion K (.inl v)) (x : placeCompletion K (.inl v)) =
      ((m : ℤ) : WithTop ℤ)) :
    Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x ∈ (exponentMod v n).ker ↔
      (n : ℤ) ∣ m := by
  rw [MonoidHom.mem_ker]
  change Multiplicative.ofAdd (((Multiplicative.toAdd (unitsExponent v _) : ℤ) : ZMod n)) = 1 ↔ _
  rw [toAdd_unitsExponent_eq v x hm, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_neg]

end Exponent

theorem diag_injective' (F : Type*) [Field F] :
    Function.Injective (diagonalMatrixUnits F : (Fin 2 → Fˣ) → _) := by
  intro t t' h
  funext i
  apply Units.ext
  have := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) i i) h
  simpa [GroupScheme.GeneralLinear.diagonalMatrixUnits_val] using this

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

variable {S : Finset (FinitePlace K)}

/-- Outside `S`, an element over a diagonal matrix lies in the local inducing torus exactly when
`n` divides the orders of the diagonal entries. -/
theorem mem_localTorus_iff_dvd {v : FinitePlace K} (hv : v ∉ S)
    {m : ((D₀).localCocycle (.inl v)).Extension} {t : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hm : projection _ m = diagonalMatrixUnits _ t) {k : Fin 2 → ℤ}
    (hk : ∀ i, FML.ord (placeCompletion K (.inl v)) (t i : placeCompletion K (.inl v)) =
      ((k i : ℤ) : WithTop ℤ)) :
    m ∈ kpRankTwoWhittakerLocalTorus (D₀) S (.inl v) ↔ ∀ i, (n : ℤ) ∣ k i := by
  rw [mem_localTorus_iff (D₀) S (.inl v)]
  constructor
  · rintro ⟨t', ht', hm'⟩
    rw [hm] at hm'
    have htt := diag_injective' _ hm'
    subst htt
    rw [mem_coordinates_inl_of_not_mem S hv] at ht'
    exact fun i => (mem_exponentMod_ker_iff n v (t i) (hk i)).mp (ht' i)
  · intro h
    refine ⟨t, ?_, hm⟩
    rw [mem_coordinates_inl_of_not_mem S hv]
    exact fun i => (mem_exponentMod_ker_iff n v (t i) (hk i)).mpr (h i)

include hcoeff in
/-- Outside `S`, the section vanishes at an element over a diagonal matrix that is not in the
local inducing torus. -/
theorem mem_localTorus_of_section_ne_zero (P : SectionData (D₀) S) {v : FinitePlace K}
    (hv : v ∉ S) {m : ((D₀).localCocycle (.inl v)).Extension}
    {t : Fin 2 → (placeCompletion K (.inl v))ˣ} (hm : projection _ m = diagonalMatrixUnits _ t)
    (hne : P.F (.inl v) m ≠ 0) : m ∈ kpRankTwoWhittakerLocalTorus (D₀) S (.inl v) := by
  by_contra hmT
  exact hne (section_eq_zero_of_separating (D₀) S P.L P.hB P.ωStar P.ε P.F P.hε P.hFtorus
    P.hFright P.hL P.hεinj hv (exists_separating hζ hc ρ hJ s hs hcoeff S P.L.tameAway hv hm hmT))

variable (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)

include hcoeff in
/-- **The support of the pieces outside `S`.** If `g_v` lies over `diag(s₀, s₁)` with entries of
orders `a₀, a₁`, a nonzero piece in degree `k` has `k ≥ 0` and `n ∣ a₀ + k`, `n ∣ a₁ - k`. -/
theorem dvd_of_localPiece_ne_zero (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∉ S)
    {sg : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hg : projection _ (gElt (D₀) P y t γ v) = diagonalMatrixUnits _ sg) {a : Fin 2 → ℤ}
    (ha : ∀ i, FML.ord (placeCompletion K (.inl v)) (sg i : placeCompletion K (.inl v)) =
      ((a i : ℤ) : WithTop ℤ))
    {k : ℤ} (hne : localPiece (D₀) P ψ μ y t γ v k ≠ 0) :
    0 ≤ k ∧ (n : ℤ) ∣ a 0 + k ∧ (n : ℤ) ∣ a 1 - k := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  unfold localPiece at hne
  simp only [hv, ite_false] at hne
  unfold shellPiece at hne
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · exfalso
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hne
    exact hne rfl
  · rw [ite_eq_left rfl] at hne
    have hF : P.F (.inl v) (gElt (D₀) P y t γ v) ≠ 0 := by
      intro h
      apply hne
      split_ifs <;> simp [h]
    have hT := mem_localTorus_of_section_ne_zero hζ hc ρ hJ s hs hcoeff P hv hg hF
    have h := (mem_localTorus_iff_dvd hζ hc ρ hJ s hs hv hg ha).mp hT
    exact ⟨le_rfl, by simpa using h 0, by simpa using h 1⟩
  · rw [ite_eq_right (by omega), ite_eq_left hk] at hne
    obtain ⟨x, hx, hFx⟩ : ∃ x ∈ ordShell (lElt t v - k), P.F (.inl v) (gElt (D₀) P y t γ v *
        P.w₀ v * P.u v (Multiplicative.ofAdd (x * rElt t v))) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      rw [hall x hx, mul_zero]
    have hx' : FML.ord (placeCompletion K (.inl v)) x = ((lElt t v - k : ℤ) : WithTop ℤ) := hx
    have hx0 : x ≠ 0 := ne_zero_of_mem_ordShell hx
    have hr := ord_rElt t v
    have hr0 : rElt t v ≠ 0 := by
      intro h
      rw [h, FML.ord_zero] at hr
      exact WithTop.top_ne_coe hr
    set z : (placeCompletion K (.inl v))ˣ := Units.mk0 (x * rElt t v) (mul_ne_zero hx0 hr0)
      with hzdef
    have hzo : FML.ord (placeCompletion K (.inl v)) (z : placeCompletion K (.inl v)) =
        ((-k : ℤ) : WithTop ℤ) := by
      rw [hzdef, Units.val_mk0, FML.ord_mul, hx', hr, ← WithTop.coe_add]
      congr 1
      ring
    have hz : ((z⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) ∈
        kpNumberFieldIntegralRings (.inl v) := by
      refine (mem_integralRing_iff_ord' v _).mpr ?_
      rw [Units.val_inv_eq_inv_val, (FML.ord _).map_inv, hzo,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      exact WithTop.coe_le_coe.mpr (by omega)
    have h1 := section_weyl_upper_of_nonintegral (D₀) S P.L P.F P.hFright P.u P.hu P.w₀ P.hw₀
      P.hFunip hv hg z hz
    rw [hzdef, Units.val_mk0] at h1
    rw [h1] at hFx
    set τ := (D₀).localCocycle (.inl v)
    have hWz : weylWord τ n (-z⁻¹) = diagLift τ n z⁻¹ * weylWord τ n (-1) := by
      change _ = weylWord τ n (-z⁻¹) * weylWord τ n 1 * weylWord τ n (-1)
      rw [mul_assoc, weylWord_one_mul_neg_one τ n hn hA, mul_one]
    have hk1 : weylWord τ n (-1) * P.w₀ v ∈ (D₀).liftedLevel (.inl v) :=
      mul_mem (weylWord_mem_liftedLevel (D₀) (.inl v) (P.L.tameAway v hv)
        (units_mem_neg (one_mem_units (.inl v)))) (P.hw₀L v hv)
    have heq : gElt (D₀) P y t γ v * (weylWord τ n (-z⁻¹) * P.w₀ v) =
        (gElt (D₀) P y t γ v * diagLift τ n z⁻¹) * (weylWord τ n (-1) * P.w₀ v) := by
      rw [hWz]
      group
    rw [heq, section_mul_liftedLevel (D₀) S P.L P.F P.hFright hv _ hk1] at hFx
    have hm : projection τ (gElt (D₀) P y t γ v * diagLift τ n z⁻¹) =
        diagonalMatrixUnits _ (sg * ![z⁻¹, z⁻¹⁻¹]) := by
      rw [map_mul, hg, projection_diagLift τ n hn hA, ← map_mul]
    have hord : ∀ i, FML.ord (placeCompletion K (.inl v))
        (((sg * ![z⁻¹, z⁻¹⁻¹]) i : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) =
          ((![a 0 + k, a 1 - k] i : ℤ) : WithTop ℤ) := by
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · show FML.ord _ (((sg 0 * z⁻¹ : (placeCompletion K (.inl v))ˣ)) : placeCompletion K (.inl v)) =
          ((a 0 + k : ℤ) : WithTop ℤ)
        rw [Units.val_mul, FML.ord_mul, ha 0, Units.val_inv_eq_inv_val, (FML.ord _).map_inv, hzo,
          ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
        congr 1
        ring
      · show FML.ord _ (((sg 1 * z⁻¹⁻¹ : (placeCompletion K (.inl v))ˣ)) :
          placeCompletion K (.inl v)) = ((a 1 - k : ℤ) : WithTop ℤ)
        rw [inv_inv, Units.val_mul, FML.ord_mul, ha 1, hzo, ← WithTop.coe_add]
        congr 1
    have hT := mem_localTorus_of_section_ne_zero hζ hc ρ hJ s hs hcoeff P hv hm hFx
    have h := (mem_localTorus_iff_dvd hζ hc ρ hJ s hs hv hm hord).mp hT
    exact ⟨hk.le, by simpa using h 0, by simpa using h 1⟩

omit [NeZero n] in
/-- The order of the image of a field element at a finite place is its principal divisor. -/
theorem ord_mapPlaceUnit (v : FinitePlace K) (x : Kˣ) :
    FML.ord (placeCompletion K (.inl v)) ((mapPlaceUnit (.inl v) x : (placeCompletion K (.inl v))ˣ) :
      placeCompletion K (.inl v)) = ((HeckeDivisor.principalDivisor x v : ℤ) : WithTop ℤ) := by
  change FML.ord _ (algebraMap K (placeCompletion K (.inl v)) (x : K)) = _
  rw [ord_algebraMap' v x.ne_zero, KPRankTwoGaussSummability.valuation_eq_exp_principalDivisor,
    WithZero.log_exp, neg_neg]

include hcoeff hTor in
/-- **Rational points of the inducing torus.** The rational lift of `diag(q₀, q₁)` lies in
`H̃_*` when `q₀` is an `n`-th power at the places of `S` and `n` divides the orders of `q₀` and
`q₁` at the finite places outside `S`. -/
theorem mem_adelicTorus_of_local (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ)) (q : Fin 2 → Kˣ)
    (hS : ∀ v ∈ S, ∃ b : (placeCompletion K (.inl v))ˣ, b ^ n = mapPlaceUnit (.inl v) (q 0))
    (hnS : ∀ v ∉ S, ∀ i, (n : ℤ) ∣ HeckeDivisor.principalDivisor (q i) v) :
    σ₀ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus (D₀) S := by
  refine ⟨y q, fun v => ?_, hy q⟩
  have hp := projection_y hζ hc ρ hJ s hs hcoeff hTor y hy q v
  rcases v with v | w
  · by_cases hv : v ∈ S
    · refine (mem_localTorus_iff (D₀) S (.inl v) _).mpr ⟨_, ?_, hp⟩
      rw [mem_coordinates_inl_of_mem S hv]
      obtain ⟨b, hb⟩ := hS v hv
      refine ⟨Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom b, ?_⟩
      exact (map_pow (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom) b n).symm.trans
        (congrArg (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom) hb)
    · exact (mem_localTorus_iff_dvd hζ hc ρ hJ s hs hv hp (fun i => ord_mapPlaceUnit v (q i))).mpr
        (hnS v hv)
  · exact (mem_localTorus_iff (D₀) S (.inr w) _).mpr ⟨_, mem_coordinates_inr S w _, hp⟩

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
