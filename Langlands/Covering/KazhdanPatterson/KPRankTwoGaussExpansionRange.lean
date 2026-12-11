import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionFibreSum
import Langlands.Covering.KazhdanPatterson.KPSUnitPowerDetectionProof

/-! # The terms of the rank-two Whittaker expression outside the translates of moduli -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit divisorPlaces)
open KPRankTwoGaussSummability (modulusDivisor modulusDivisor_apply)
open HeckeDivisor (principalDivisor principalDivisor_mul principalDivisor_inv)
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open Langlands.ClassFieldTheory.Global (localPowers)
open scoped NumberField

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
    (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (KTheory.placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)

section Local

include hcoeff hTor in
/-- The element `g_v` of a term lies over `diag(γ₀ t₁, γ₁ t₀)`. -/
theorem projection_gElt (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    (γ : Fin 2 → Kˣ) (v : FinitePlace K) :
    projection _ (gElt (D₀) P y t γ v) = diagonalMatrixUnits _
      (fun i => mapPlaceUnit (.inl v) (![γ 0 * t 1, γ 1 * t 0] i)) := by
  unfold gElt
  rw [map_mul, map_mul, map_mul, map_inv, P.hw₀ v,
    projection_y hζ hc ρ hJ s hs hcoeff hTor y hy γ (.inl v),
    projection_y hζ hc ρ hJ s hs hcoeff hTor y hy t (.inl v), weyl_conj_diag, ← map_mul]
  congr 1
  funext i
  fin_cases i <;> simp [map_mul, Fin.revPerm_apply]

/-- **The Jacquet factor at a place of `S`.** If it does not vanish, the first entry of the
diagonal under `g_v` is an `n`-th power at `v`. -/
theorem mem_localPowers_of_jacquetFactor_ne_zero (e : FinitePlace K → ℤ)
    (hjac : ∀ γ, ∀ v ∈ S, letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
      jacquetFactor (D₀) P ψ μ y t γ v =
        kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
          ∫ x in (FML.lattice (KTheory.placeCompletion K (.inl v)) (e v + lElt t v) : Set _),
            localAddChar ψ v (-x) ∂μ v)
    (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∈ S)
    {sg : Fin 2 → (KTheory.placeCompletion K (.inl v))ˣ}
    (hg : projection _ (gElt (D₀) P y t γ v) = diagonalMatrixUnits _ sg)
    (hne : jacquetFactor (D₀) P ψ μ y t γ v ≠ 0) :
    Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (sg 0) ∈ localPowers v n := by
  rw [hjac γ v hv] at hne
  have hT := (weight_ne_zero_iff (D₀) S P.hB P.ωStar).mp (left_ne_zero_of_mul hne)
  obtain ⟨t', ht', hp⟩ := (mem_localTorus_iff (D₀) S (.inl v) _).mp hT
  rw [hg] at hp
  have htt := diag_injective' _ hp
  subst htt
  exact (mem_coordinates_inl_of_mem S hv sg).mp ht'

include hcoeff in
/-- **The Jacquet factor outside `S`.** If it does not vanish, `n` divides the sum of the orders of
the diagonal entries under `g_v`. -/
theorem dvd_of_jacquetFactor_ne_zero (hy' : ∀ v, projection ((D₀).localCocycle (.inl v))
      (y t (.inl v)) = diagonalMatrixUnits _ (fun i => mapPlaceUnit (.inl v) (t i)))
    (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∉ S)
    {sg : Fin 2 → (KTheory.placeCompletion K (.inl v))ˣ}
    (hg : projection _ (gElt (D₀) P y t γ v) = diagonalMatrixUnits _ sg) {a : Fin 2 → ℤ}
    (ha : ∀ i, FML.ord (KTheory.placeCompletion K (.inl v))
      (sg i : KTheory.placeCompletion K (.inl v)) = ((a i : ℤ) : WithTop ℤ))
    (hne : jacquetFactor (D₀) P ψ μ y t γ v ≠ 0) : (n : ℤ) ∣ a 0 + a 1 := by
  classical
  let _ : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
  have hn : (n : KTheory.placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  obtain ⟨x, hx⟩ : ∃ x, P.F (.inl v) (y γ (.inl v) * P.w₀ v * P.u v (Multiplicative.ofAdd x) *
      y t (.inl v)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold jacquetFactor kpRankTwoWhittakerLocalJacquetIntegral
    simp only [hall, mul_zero, integral_zero]
  rw [jacquet_integrand_eq (D₀) P.u P.hu P.w₀ (y γ (.inl v)) (y t (.inl v)) (hy' v) x] at hx
  set z : KTheory.placeCompletion K (.inl v) := x * ((mapPlaceUnit (.inl v) (t 1) :
    (KTheory.placeCompletion K (.inl v))ˣ) : KTheory.placeCompletion K (.inl v)) *
      (((mapPlaceUnit (.inl v) (t 0))⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ) :
        KTheory.placeCompletion K (.inl v)) with hzdef
  change P.F (.inl v) (gElt (D₀) P y t γ v * P.w₀ v * P.u v (Multiplicative.ofAdd z)) ≠ 0 at hx
  by_cases hz : z ∈ kpNumberFieldIntegralRings (K := K) (.inl v)
  · rw [section_weyl_upper_of_integral (D₀) S P.L P.F P.hFright P.u P.hu P.w₀ hv (P.hw₀L v hv) _
      hz] at hx
    have hT := mem_localTorus_of_section_ne_zero hζ hc ρ hJ s hs hcoeff P hv hg hx
    have h := (mem_localTorus_iff_dvd hζ hc ρ hJ s hs hv hg ha).mp hT
    exact dvd_add (h 0) (h 1)
  · have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, FML.ord (KTheory.placeCompletion K (.inl v)) z =
        ((k : ℤ) : WithTop ℤ) := by
      have hne : FML.ord (KTheory.placeCompletion K (.inl v)) z ≠ ⊤ :=
        (FML.ord_ne_top_iff _).mpr hz0
      exact WithTop.ne_top_iff_exists.mp hne |>.imp fun a ha => ha.symm
    have hk0 : k < 0 := by
      by_contra hk0
      have hle : ((0 : ℤ) : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
      rw [← hk] at hle
      exact hz ((mem_integralRing_iff_ord' v z).mpr hle)
    set zu : (KTheory.placeCompletion K (.inl v))ˣ := Units.mk0 z hz0 with hzu
    have hzo : FML.ord (KTheory.placeCompletion K (.inl v)) (zu : KTheory.placeCompletion K (.inl v))
        = ((k : ℤ) : WithTop ℤ) := by rw [hzu, Units.val_mk0, hk]
    have hzinv : ((zu⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ) :
        KTheory.placeCompletion K (.inl v)) ∈ kpNumberFieldIntegralRings (.inl v) := by
      refine (mem_integralRing_iff_ord' v _).mpr ?_
      rw [Units.val_inv_eq_inv_val, (FML.ord _).map_inv, hzo,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      exact WithTop.coe_le_coe.mpr (by omega)
    have h1 := section_weyl_upper_of_nonintegral (D₀) S P.L P.F P.hFright P.u P.hu P.w₀ P.hw₀
      P.hFunip hv hg zu hzinv
    rw [hzu, Units.val_mk0] at h1
    rw [h1] at hx
    set τ := (D₀).localCocycle (.inl v)
    have hWz : weylWord τ n (-zu⁻¹) = diagLift τ n zu⁻¹ * weylWord τ n (-1) := by
      change _ = weylWord τ n (-zu⁻¹) * weylWord τ n 1 * weylWord τ n (-1)
      rw [mul_assoc, weylWord_one_mul_neg_one τ n hn hA, mul_one]
    have hk1 : weylWord τ n (-1) * P.w₀ v ∈ (D₀).liftedLevel (.inl v) :=
      mul_mem (weylWord_mem_liftedLevel (D₀) (.inl v) (P.L.tameAway v hv)
        (units_mem_neg (one_mem_units (.inl v)))) (P.hw₀L v hv)
    have heq : gElt (D₀) P y t γ v * (weylWord τ n (-zu⁻¹) * P.w₀ v) =
        (gElt (D₀) P y t γ v * diagLift τ n zu⁻¹) * (weylWord τ n (-1) * P.w₀ v) := by
      rw [hWz]
      group
    rw [heq, section_mul_liftedLevel (D₀) S P.L P.F P.hFright hv _ hk1] at hx
    have hm : projection τ (gElt (D₀) P y t γ v * diagLift τ n zu⁻¹) =
        diagonalMatrixUnits _ (sg * ![zu⁻¹, zu⁻¹⁻¹]) := by
      rw [map_mul, hg, projection_diagLift τ n hn hA, ← map_mul]
    have hord : ∀ i, FML.ord (KTheory.placeCompletion K (.inl v))
        (((sg * ![zu⁻¹, zu⁻¹⁻¹]) i : (KTheory.placeCompletion K (.inl v))ˣ) :
          KTheory.placeCompletion K (.inl v)) = ((![a 0 - k, a 1 + k] i : ℤ) : WithTop ℤ) := by
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · show FML.ord _ (((sg 0 * zu⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ)) :
          KTheory.placeCompletion K (.inl v)) = ((a 0 - k : ℤ) : WithTop ℤ)
        rw [Units.val_mul, FML.ord_mul, ha 0, Units.val_inv_eq_inv_val, (FML.ord _).map_inv, hzo,
          ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
        congr 1
      · show FML.ord _ (((sg 1 * zu⁻¹⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ)) :
          KTheory.placeCompletion K (.inl v)) = ((a 1 + k : ℤ) : WithTop ℤ)
        rw [inv_inv, Units.val_mul, FML.ord_mul, ha 1, hzo, ← WithTop.coe_add]
    have hT := mem_localTorus_of_section_ne_zero hζ hc ρ hJ s hs hcoeff P hv hm hx
    have h := (mem_localTorus_iff_dvd hζ hc ρ hJ s hs hv hm hord).mp hT
    have h0 : (n : ℤ) ∣ a 0 - k := by simpa using h 0
    have h1' : (n : ℤ) ∣ a 1 + k := by simpa using h 1
    have := dvd_add h0 h1'
    rwa [show a 0 - k + (a 1 + k) = a 0 + a 1 by ring] at this

end Local

section Dichotomy

include hcoeff hTor in
/-- **Terms outside the translates of moduli.** Every rational diagonal element either lies in the
class of the translate of a modulus modulo `Q`, or has a vanishing local Jacquet factor. -/
theorem mem_range_or_exists_jacquetFactor_eq_zero [NumberField.IsTotallyComplex K]
    (e : FinitePlace K → ℤ)
    (hjac : ∀ γ, ∀ v ∈ S, letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
      jacquetFactor (D₀) P ψ μ y t γ v =
        kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
          ∫ x in (FML.lattice (KTheory.placeCompletion K (.inl v)) (e v + lElt t v) : Set _),
            localAddChar ψ v (-x) ∂μ v)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    (hS : IsPrincipalIdealRing R[K, S]) (γ : Fin 2 → Kˣ) :
    (∃ C : KPGaussModulusClass K S n, (QuotientGroup.mk γ : (Fin 2 → Kˣ) ⧸
        rationalTorus (D₀) S σ₀) = fibreMap hζ hc ρ hJ s hs hcoeff hTor t C) ∨
      ∃ v, jacquetFactor (D₀) P ψ μ y t γ v = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hnot, hnz⟩ := hcon
  set δ₀ : Kˣ := γ 0 * t 1 with hδ₀
  set δ₁ : Kˣ := γ 1 * t 0 with hδ₁
  have hg := projection_gElt hζ hc ρ hJ s hs hcoeff hTor P y t hy γ
  have hδS : ∀ v ∈ S, ∃ b : (FiniteCompletion K v)ˣ,
      b ^ n = Units.map (algebraMap K (FiniteCompletion K v)).toMonoidHom δ₀ := by
    intro v hv
    obtain ⟨b, hb⟩ := mem_localPowers_of_jacquetFactor_ne_zero hζ hc ρ hJ s hs P ψ μ y t e hjac γ hv
      (hg v) (hnz v)
    refine ⟨b, hb.trans (Units.ext ?_)⟩
    exact completionRingEquiv_algebraMap v (δ₀ : K)
  have hδnS : ∀ v ∉ S, (n : ℤ) ∣ principalDivisor δ₀ v + principalDivisor δ₁ v := by
    intro v hv
    refine dvd_of_jacquetFactor_ne_zero hζ hc ρ hJ s hs hcoeff P ψ μ y t
      (fun v => projection_y hζ hc ρ hJ s hs hcoeff hTor y hy t (.inl v)) γ hv (hg v)
      (a := ![principalDivisor δ₀ v, principalDivisor δ₁ v]) ?_ (hnz v)
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact ord_mapPlaceUnit v δ₀
    · exact ord_mapPlaceUnit v δ₁
  obtain ⟨B, hB⟩ := exists_principalDivisor_eq hS
    ((principalDivisor δ₀).mapRange (fun z : ℤ => |z|) abs_zero)
  set cval : Kˣ := δ₀⁻¹ * B ^ n with hcval
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast NeZero.one_le
  have hpdc : ∀ w ∉ S, principalDivisor cval w = -principalDivisor δ₀ w +
      n * |principalDivisor δ₀ w| := by
    intro w hw
    rw [hcval, principalDivisor_mul, principalDivisor_inv,
      SIntegerPowerDecomposition.principalDivisor_pow, Finsupp.add_apply, Finsupp.neg_apply,
      Finsupp.smul_apply, hB w hw, Finsupp.mapRange_apply, nsmul_eq_mul]
  have hint : (cval : K) ∈ R[K, S] := fun w hw => by
    rw [KPRankTwoGaussSummability.valuation_eq_exp_principalDivisor, hpdc w hw,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    have h1 := abs_nonneg (principalDivisor δ₀ w)
    have h2 := le_abs_self (principalDivisor δ₀ w)
    nlinarith
  have hloc : cval ∈ kpGaussLocallyNthPowers S n := by
    refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_iInf.mpr fun v => ?_, Subgroup.mem_iInf.mpr fun w => ?_⟩
    · change Units.map (algebraMap K (FiniteCompletion K v.val)).toMonoidHom cval ∈
        unitsPow (FiniteCompletion K v.val) n
      obtain ⟨b, hb⟩ := hδS v.val v.property
      refine mem_unitsPow.mpr ⟨b⁻¹ * Units.map (algebraMap K (FiniteCompletion K v.val)).toMonoidHom B,
        ?_⟩
      rw [mul_pow, inv_pow, hb, ← map_pow, ← map_inv, ← map_mul]
    · change Units.map (algebraMap K (InfiniteCompletion K w)).toMonoidHom cval ∈
        unitsPow (InfiniteCompletion K w) n
      obtain ⟨z, hz⟩ := mem_powMonoidHom_range_of_isTotallyComplex n w
        (Units.map (algebraMap K (InfiniteCompletion K w)).toMonoidHom cval)
      exact mem_unitsPow.mpr ⟨z, hz⟩
  set c : KPGaussModulus K S n := ⟨cval, hint, hloc⟩
  apply hnot (Quotient.mk _ c)
  unfold fibreMap
  rw [QuotientGroup.eq]
  have hq : (translate t c.val)⁻¹ * γ = ![B ^ n, δ₀ * δ₁ * (B ^ n)⁻¹] := by
    funext i
    apply Units.ext
    fin_cases i <;> simp [translate, c, hcval, hδ₀, hδ₁] <;> field_simp
  have hmem1 : (translate t c.val)⁻¹ * γ ∈ rationalTorus (D₀) S σ₀ := by
    change σ₀ (diagonalMatrixUnits K ((translate t c.val)⁻¹ * γ)) ∈
      kpRankTwoWhittakerAdelicTorus (D₀) S
    rw [hq]
    refine mem_adelicTorus_of_local hζ hc ρ hJ s hs hcoeff hTor y hy _ (fun v _ =>
      ⟨mapPlaceUnit (.inl v) B, by simp [map_pow]⟩) ?_
    intro w hw i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        SIntegerPowerDecomposition.principalDivisor_pow, Finsupp.smul_apply, nsmul_eq_mul]
      exact Dvd.intro _ rfl
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        principalDivisor_mul, principalDivisor_inv, SIntegerPowerDecomposition.principalDivisor_pow,
        Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, nsmul_eq_mul]
      have h := hδnS w hw
      have h2 : (n : ℤ) ∣ (n : ℤ) * principalDivisor B w := Dvd.intro _ rfl
      have := dvd_sub h h2
      simpa [sub_eq_add_neg, add_assoc] using this
  have hmem2 : (translate t c.val)⁻¹ * translate t (Quotient.mk _ c : KPGaussModulusClass K S n).out.val
      ∈ rationalTorus (D₀) S σ₀ :=
    translate_inv_mul_mem hζ hc ρ hJ s hs hcoeff hTor y hy t c _ fun w hw => by
      rw [principalDivisor_eq_of_class_eq (Quotient.out_eq (Quotient.mk _ c)).symm hw, sub_self]
      exact dvd_zero _
  have := mul_mem (inv_mem hmem1) hmem2
  rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this

end Dichotomy

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
