import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionPhi
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletSummability

/-! # The coefficient of a modulus in the Euler expansion of the rank-two Whittaker terms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit divisorPlaces)
open KPRankTwoGaussPrime (gaussLocalK gaussProd)
open KPRankTwoGaussSummability (modulusDivisor modulusDivisor_apply)
open HeckeDivisor (principalDivisor)
open scoped NNReal

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

section Generic

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (S : Finset (FinitePlace K))
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)

theorem weight_one (v : NumberFieldPlace K) :
    kpRankTwoWhittakerLocalWeight D S hB ωStar v 1 = 1 := by
  rw [weight_of_mem D S hB ωStar (one_mem _)]
  have h : (⟨1, one_mem _⟩ : kpRankTwoWhittakerLocalTorus D S v) = 1 := rfl
  rw [h, map_one, Units.val_one]

theorem weight_inv_of_mem {v : NumberFieldPlace K} {x : (D.localCocycle v).Extension}
    (hx : x ∈ kpRankTwoWhittakerLocalTorus D S v) :
    kpRankTwoWhittakerLocalWeight D S hB ωStar v x⁻¹ =
      (kpRankTwoWhittakerLocalWeight D S hB ωStar v x)⁻¹ := by
  have h := weight_mul_of_mem_right D S hB ωStar x⁻¹ hx
  rw [inv_mul_cancel, weight_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

end Generic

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

section Local

variable (S : Finset (FinitePlace K))

include hcoeff in
theorem diagLift_npow_mem_localTorus (v : NumberFieldPlace K) (b : (placeCompletion K v)ˣ) :
    diagLift ((D₀).localCocycle v) n (b ^ n) ∈ kpRankTwoWhittakerLocalTorus (D₀) S v := by
  rw [diagLift_eq hζ hc ρ hJ s hs hcoeff v, map_pow, coefficient_pow, map_one, one_mul]
  exact coroot_pow_mem_localTorus hζ hc ρ hJ s hs S v b

include hcoeff in
/-- The local weight of `ζ f_v(c)⁻¹` when `c` is an `n`-th power at `v`. -/
theorem weight_inl_mul_diagLift_inv (P : SectionData (D₀) S) (v : NumberFieldPlace K)
    (ζ : rootsOfUnity n K) {c : Kˣ} (hcp : ∃ b : (placeCompletion K v)ˣ, b ^ n = mapPlaceUnit v c) :
    kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar v
        (inl _ ζ * (diagLift ((D₀).localCocycle v) n (mapPlaceUnit v c))⁻¹) =
      ((P.ε ζ : ℂˣ) : ℂ) *
        (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar v
          (diagLift ((D₀).localCocycle v) n (mapPlaceUnit v c)))⁻¹ := by
  obtain ⟨b, hb⟩ := hcp
  have hmem : diagLift ((D₀).localCocycle v) n (mapPlaceUnit v c) ∈
      kpRankTwoWhittakerLocalTorus (D₀) S v := by
    rw [← hb]
    exact diagLift_npow_mem_localTorus hζ hc ρ hJ s hs hcoeff S v b
  rw [weight_inl_mul (D₀) S P.hB P.ωStar P.ε P.hε,
    weight_inv_of_mem (D₀) S P.hB P.ωStar hmem]

variable {S} (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)

include hcoeff in
/-- **The piece at a place of `S`.** If the Jacquet factor at `v ∈ S` is the local weight of
`g_v` times the integral of `ψ_v(-x)` over the lattice of order `e + l`, on which `ψ_v` is trivial,
and `g_v = ζ f_v(c)⁻¹` with `c` an `n`-th power at `v`, then the piece is
`ε(ζ) ν_v(f_v(c))⁻¹ vol(𝔭^{e+l})`. -/
theorem localPiece_of_mem (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∈ S) (e : ℤ)
    (hjac : letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      jacquetFactor (D₀) P ψ μ y t γ v =
        kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
          ∫ x in (FML.lattice (placeCompletion K (.inl v)) (e + lElt t v) : Set _),
            localAddChar ψ v (-x) ∂μ v)
    (hψS : ∀ x ∈ FML.lattice (placeCompletion K (.inl v)) (e + lElt t v),
      localAddChar ψ v (-x) = 1)
    (ζ : rootsOfUnity n K) (c : Kˣ)
    (hgE : gElt (D₀) P y t γ v =
      inl _ ζ * (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c))⁻¹)
    (hcp : ∃ b : (placeCompletion K (.inl v))ˣ, b ^ n = mapPlaceUnit (.inl v) c) :
    localPiece (D₀) P ψ μ y t γ v 0 =
      ((P.ε ζ : ℂˣ) : ℂ) *
        (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v)
          (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c)))⁻¹ *
        (letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _;
          (μ v).real (FML.lattice (placeCompletion K (.inl v)) (e + lElt t v) : Set _)) := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  unfold localPiece
  rw [ite_eq_left hv, ite_eq_left rfl, hjac, hgE,
    weight_inl_mul_diagLift_inv hζ hc ρ hJ s hs hcoeff S P (.inl v) ζ hcp,
    setIntegral_congr_fun (isClosed_lattice _).measurableSet hψS, setIntegral_const,
    Complex.real_smul, mul_one]

omit [NeZero n] in
theorem valuation_ratio_eq (v : FinitePlace K) :
    v.valuation K ((t 0 : K) / (t 1 : K)) = WithZero.exp (-lElt t v) := by
  have hX0 : (t 0 : K) / (t 1 : K) ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  have hv0 : v.valuation K ((t 0 : K) / (t 1 : K)) ≠ 0 := (map_ne_zero _).mpr hX0
  rw [lElt, show (t 1 : K) * ((t 0)⁻¹ : Kˣ) = ((t 0 : K) / (t 1 : K))⁻¹ by
    rw [Units.val_inv_eq_inv_val, inv_div, div_eq_mul_inv], map_inv₀,
    WithZero.log_inv, neg_neg, WithZero.exp_log hv0]

/-- The volume of the lattice of order `m` at a finite place. -/
def vol (v : FinitePlace K) (m : ℤ) : ℝ :=
  letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  (μ v).real (FML.lattice (placeCompletion K (.inl v)) m : Set _)

include hcoeff in
open Classical in
/-- **The pieces of a translate in the degrees of its modulus.** For a modulus `c` and
`g_v = ζ_v f_v(c)⁻¹` at every finite place, the piece at `v` in the degree `ord_v(c)` (zero on `S`)
is `ε(ζ_v)` times `ν_v(f_v(c))⁻¹ vol(𝔭^{e_v + l_v})` on `S`, and times
`vol(𝔭^{l_v})` and the local Gauss sum (when `ord_v(c) > 0`) outside `S`. -/
theorem localPiece_modulusDivisor (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (e : FinitePlace K → ℤ)
    (hjac : ∀ γ, ∀ v ∈ S, letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      jacquetFactor (D₀) P ψ μ y t γ v =
        kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
          ∫ x in (FML.lattice (placeCompletion K (.inl v)) (e v + lElt t v) : Set _),
            localAddChar ψ v (-x) ∂μ v)
    (hψS : ∀ v ∈ S, ∀ x ∈ FML.lattice (placeCompletion K (.inl v)) (e v + lElt t v),
      localAddChar ψ v (-x) = 1)
    (hX : ∀ v ∉ S, v.valuation K ((t 0 : K) / (t 1 : K)) ≤ 1)
    (c : KPGaussModulus K S n) (ζ : FinitePlace K → rootsOfUnity n K)
    (hgE : ∀ v, gElt (D₀) P y t (translate t c.val) v =
      inl _ (ζ v) * (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c.val))⁻¹)
    (v : FinitePlace K) :
    localPiece (D₀) P ψ μ y t (translate t c.val) v (modulusDivisor c v) =
      ((P.ε (ζ v) : ℂˣ) : ℂ) *
        ((if v ∈ S then (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v)
            (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c.val)))⁻¹ else 1) *
          ((vol μ v ((if v ∈ S then e v else 0) + lElt t v) : ℝ) : ℂ) *
          (if v ∈ divisorPlaces S c.val then
            gaussLocalK hζ S P.ε⁻¹ ψ ((t 0 : K) / (t 1 : K)) c.val v else 1)) := by
  by_cases hv : v ∈ S
  · have hdiv : v ∉ divisorPlaces S c.val :=
      fun h => (KPRankTwoGaussFactor.mem_divisorPlaces.mp h).1 hv
    rw [modulusDivisor_apply, ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, ite_eq_right hdiv, mul_one,
      localPiece_of_mem hζ hc ρ hJ s hs hcoeff P ψ μ y t _ hv (e v) (hjac _ v hv) (hψS v hv)
        (ζ v) c.val (hgE v)
        (KPRankTwoGaussPrime.mapPlaceUnit_isNthPower c.property.2 (.inl v) hv)]
    unfold vol
    ring
  · have hl0 : 0 ≤ lElt t v := by
      have h := hX v hv
      rw [valuation_ratio_eq, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
      omega
    have hXv : v.valuation K ((t 0 : K) / (t 1 : K)) = WithZero.exp (-((lElt t v).toNat : ℤ)) := by
      rw [valuation_ratio_eq, Int.toNat_of_nonneg hl0]
    have hd0 := KPRankTwoGaussSummability.principalDivisor_nonneg_of_mem c.property.1 hv
    have hcv : v.valuation K (c.val : K) =
        WithZero.exp (-((principalDivisor c.val v).toNat : ℤ)) := by
      rw [KPRankTwoGaussSummability.valuation_eq_exp_principalDivisor, Int.toNat_of_nonneg hd0]
    rw [modulusDivisor_apply, ite_eq_right hv, ite_eq_right hv, ite_eq_right hv, zero_add, one_mul]
    by_cases hdiv : v ∈ divisorPlaces S c.val
    · have hpos : 1 ≤ (principalDivisor c.val v).toNat := by
        have h := (KPRankTwoGaussFactor.mem_divisorPlaces.mp hdiv).2
        rw [hcv, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
        omega
      rw [ite_eq_left hdiv, ← Int.toNat_of_nonneg hd0,
        localPiece_eq_gaussLocalK hζ hc ρ hJ s hs hcoeff P ψ μ y t hψ hHaar _ hv (ζ v) c.val
          (hgE v) hpos hcv hXv]
      unfold vol
      rw [Int.toNat_of_nonneg hl0]
      ring
    · have hzero : principalDivisor c.val v = 0 := by
        by_contra h
        refine hdiv (KPRankTwoGaussFactor.mem_divisorPlaces.mpr ⟨hv, ?_⟩)
        rw [hcv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      have hcv1 : v.valuation K (c.val : K) = 1 := by
        rw [hcv, hzero]
        rfl
      rw [ite_eq_right hdiv, hzero,
        localPiece_zero_of_unit hζ hc ρ hJ s hs P ψ μ y t _ hv (ζ v) c.val (hgE v) hcv1 hXv]
      unfold vol
      rw [Int.toNat_of_nonneg hl0]
      ring

omit [NeZero n] in
theorem vol_eq (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure) (v : FinitePlace K) (m : ℤ) :
    vol μ v m = (Ideal.absNorm v.asIdeal : ℝ) ^ (-m) * vol μ v 0 := by
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar v
  have hq : LocalField.residueCardinality (placeCompletion K (.inl v)) = Ideal.absNorm v.asIdeal :=
    residueCardinality_eq v
  unfold vol
  rw [measureReal_lattice (μ v) m 0, hq, zero_sub]

omit [NeZero n] in
theorem norm_algebraMap_ratio (v : FinitePlace K) :
    ‖algebraMap K (FiniteCompletion K v) ((t 0 : K) / (t 1 : K))‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-lElt t v) := by
  have hX0 : (t 0 : K) / (t 1 : K) ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  rw [KPRankTwoGaussSummability.norm_algebraMap_finiteCompletion v hX0, valuation_ratio_eq,
    WithZero.log_exp]

omit [NumberField K] [NeZero n] in
theorem norm_algebraMap_infinite (w : InfinitePlace K) (x : K) :
    ‖algebraMap K (InfiniteCompletion K w) x‖ = w x := by
  rw [NumberField.InfinitePlace.Completion.algebraMap_apply,
    ← (WithAbs.equiv w.1).apply_symm_apply x]
  exact NumberField.InfinitePlace.Completion.norm_coe (v := w) _

omit [NeZero n] in
theorem finite_mulSupport_norm_ratio :
    (mulSupport fun v : FinitePlace K =>
      ‖algebraMap K (FiniteCompletion K v) ((t 0 : K) / (t 1 : K))‖).Finite := by
  have hX0 : (t 0 : K) / (t 1 : K) ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  refine (principalDivisor (Units.mk0 _ hX0)).support.finite_toSet.subset fun v hv => ?_
  rw [mem_mulSupport] at hv
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  apply hv
  have h := KPRankTwoGaussSummability.valuation_eq_exp_principalDivisor (Units.mk0 _ hX0) v
  rw [Units.val_mk0, h0, neg_zero, WithZero.exp_zero] at h
  rw [KPRankTwoGaussSummability.norm_algebraMap_finiteCompletion v hX0, h, WithZero.log_one,
    zpow_zero]

omit [NeZero n] in
open Classical in
/-- **The volumes and the product formula.** If the integers have volume one outside `S`, the
product over the finite places of the volumes of the lattices of order `e_v + l_v` (with `e_v = 0`
outside `S`) times the archimedean absolute values of `X = t₀ / t₁` is
`∏_{v ∈ S} q_v^{-e_v} vol(𝒪_v)`. -/
theorem finprod_vol_mul_infinite (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (hμO : ∀ v ∉ S, vol μ v 0 = 1) (e : FinitePlace K → ℤ) :
    (∏ᶠ v, vol μ v ((if v ∈ S then e v else 0) + lElt t v)) *
        ∏ w : InfinitePlace K, w ((t 0 : K) / (t 1 : K)) ^ w.mult =
      ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (-e v) * vol μ v 0 := by
  have hX0 : (t 0 : K) / (t 1 : K) ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  set A : FinitePlace K → ℝ := fun v =>
    ‖algebraMap K (FiniteCompletion K v) ((t 0 : K) / (t 1 : K))‖ with hAdef
  set B : FinitePlace K → ℝ := fun v =>
    if v ∈ S then (Ideal.absNorm v.asIdeal : ℝ) ^ (-e v) * vol μ v 0 else 1 with hBdef
  have hf : ∀ v, vol μ v ((if v ∈ S then e v else 0) + lElt t v) = A v * B v := by
    intro v
    have hq : (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (zero_lt_one.trans (one_lt_absNorm v)).ne'
    rw [vol_eq μ hHaar v, hAdef, hBdef]
    simp only
    rw [norm_algebraMap_ratio]
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv, ite_eq_left hv, neg_add, zpow_add₀ hq]
      ring
    · rw [ite_eq_right hv, ite_eq_right hv, zero_add, hμO v hv, mul_one]
  have hBsub : mulSupport B ⊆ (S : Set (FinitePlace K)) := by
    intro v hv
    by_contra hvS
    exact hv (by rw [hBdef]; simp only; rw [ite_eq_right (fun h => hvS (Finset.mem_coe.mpr h))])
  rw [finprod_congr hf, finprod_mul_distrib (finite_mulSupport_norm_ratio t)
    (S.finite_toSet.subset hBsub), finprod_eq_prod_of_mulSupport_subset B hBsub]
  have hpf := KPRankTwoGaussSummability.product_formula (Units.mk0 _ hX0)
  simp only [Units.val_mk0, norm_algebraMap_infinite] at hpf
  calc (∏ᶠ v, A v) * (∏ v ∈ S, B v) * ∏ w : InfinitePlace K, w ((t 0 : K) / (t 1 : K)) ^ w.mult
      = ((∏ w : InfinitePlace K, w ((t 0 : K) / (t 1 : K)) ^ w.mult) * ∏ᶠ v, A v) *
          ∏ v ∈ S, B v := by ring
    _ = ∏ v ∈ S, B v := by rw [hpf, one_mul]
    _ = _ := Finset.prod_congr rfl fun v hv => by rw [hBdef]; simp only; rw [ite_eq_left hv]

include hcoeff hTor in
/-- **The archimedean weights of a translate.** If `y(γ_c)_w · w y(t)_w w⁻¹ = ζ_w f_w(c)⁻¹` at
the infinite places, then the archimedean weight of `γ_c` times that of the Weyl conjugate of `t`
is `∏_w ε(ζ_w) ν_w(f_w(c))⁻¹`. -/
theorem infWeight_translate_mul (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (wInf : ∀ w : InfinitePlace K, ((D₀).localCocycle (.inr w)).Extension)
    (hwInf : ∀ w, projection ((D₀).localCocycle (.inr w)) (wInf w) =
      GeneralLinear.permutation 2 (placeCompletion K (.inr w)) Fin.revPerm)
    (c : Kˣ) (hcp : ∀ w : InfinitePlace K,
      ∃ b : (placeCompletion K (.inr w))ˣ, b ^ n = mapPlaceUnit (.inr w) c)
    (ζ : InfinitePlace K → rootsOfUnity n K)
    (hinf : ∀ w : InfinitePlace K, y (translate t c) (.inr w) *
        (s' (.inr w) * y t (.inr w) * (s' (.inr w))⁻¹) =
      inl _ (ζ w) * (diagLift ((D₀).localCocycle (.inr w)) n (mapPlaceUnit (.inr w) c))⁻¹) :
    infWeight (D₀) P y (translate t c) *
        ∏ w : InfinitePlace K, kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
          (wInf w * y t (.inr w) * (wInf w)⁻¹) =
      ∏ w : InfinitePlace K, ((P.ε (ζ w) : ℂˣ) : ℂ) *
        (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
          (diagLift ((D₀).localCocycle (.inr w)) n (mapPlaceUnit (.inr w) c)))⁻¹ := by
  unfold infWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hm : wInf w * y t (.inr w) * (wInf w)⁻¹ ∈ kpRankTwoWhittakerLocalTorus (D₀) S (.inr w) := by
    refine (mem_localTorus_iff (D₀) S (.inr w) _).mpr
      ⟨(fun i => mapPlaceUnit (.inr w) (t i)) ∘ Fin.revPerm, mem_coordinates_inr S w _, ?_⟩
    rw [map_mul, map_mul, map_inv, hwInf w,
      projection_y hζ hc ρ hJ s hs hcoeff hTor y hy t (.inr w), weyl_conj_diag]
  rw [← weight_mul_of_mem_right (D₀) S P.hB P.ωStar _ hm,
    conj_eq_of_projection_eq _ ((hwInf w).trans
      (right_of_coverMap_weyl hζ hc ρ hJ s hs hcoeff hTor hs' (.inr w)).symm), hinf w,
    weight_inl_mul_diagLift_inv hζ hc ρ hJ s hs hcoeff S P (.inr w) (ζ w) (hcp w)]

/-- The coefficients of an element of the kernel of the covering map have total `ε`-value one. -/
theorem finprod_ε_left (ε : rootsOfUnity n K →* ℂˣ) {a : (D₀).RestrictedLocalCovers}
    (ha : a ∈ (D₀).coverMap.ker) :
    (∏ᶠ v : FinitePlace K, ((ε (a (.inl v)).left : ℂˣ) : ℂ)) *
        ∏ w : InfinitePlace K, ((ε (a (.inr w)).left : ℂˣ) : ℂ) = 1 := by
  let g : rootsOfUnity n K →* ℂ := (Units.coeHom ℂ).comp ε
  have hfin := finite_mulSupport_left (D₀) a
  have hfin' : (mulSupport fun v => g (a v).left).Finite :=
    hfin.subset (mulSupport_comp_subset (map_one g) _)
  have h := (g.map_finprod hfin).symm
  rw [finprod_left_of_mem_ker (D₀) ha, map_one, finprod_sum_type _ hfin',
    finprod_eq_prod_of_fintype (fun w : InfinitePlace K => g (a (.inr w)).left)] at h
  exact h

include hcoeff hTor in
open Classical in
/-- **The coefficient of a modulus.** For a modulus `c`, the archimedean weight of the translate
`γ_c` times the product over the finite places of its pieces in the degrees of `c` is
`∏_{v ∈ S} q_v^{-e_v} vol(𝒪_v) · W⁻¹ · g(c) φ(c)`, where `W` is the archimedean weight of the
Weyl conjugate of `t` times `∏_w |X|_w`. -/
theorem coefficient_identity (A : ArithData (D₀) P) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (hμO : ∀ v ∉ S, vol μ v 0 = 1) (e : FinitePlace K → ℤ)
    (hjac : ∀ γ, ∀ v ∈ S, letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      jacquetFactor (D₀) P ψ μ y t γ v =
        kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
          ∫ x in (FML.lattice (placeCompletion K (.inl v)) (e v + lElt t v) : Set _),
            localAddChar ψ v (-x) ∂μ v)
    (hψS : ∀ v ∈ S, ∀ x ∈ FML.lattice (placeCompletion K (.inl v)) (e v + lElt t v),
      localAddChar ψ v (-x) = 1)
    (hX : ∀ v ∉ S, v.valuation K ((t 0 : K) / (t 1 : K)) ≤ 1)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (wInf : ∀ w : InfinitePlace K, ((D₀).localCocycle (.inr w)).Extension)
    (hwInf : ∀ w, projection ((D₀).localCocycle (.inr w)) (wInf w) =
      GeneralLinear.permutation 2 (placeCompletion K (.inr w)) Fin.revPerm)
    (W : ℂˣ) (hW : (W : ℂ) = ∏ w : InfinitePlace K,
      kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
          (wInf w * y t (.inr w) * (wInf w)⁻¹) *
        ((w ((t 0 : K) / (t 1 : K)) ^ w.mult : ℝ) : ℂ))
    (c : KPGaussModulus K S n) :
    infWeight (D₀) P y (translate t c.val) *
        ∏ᶠ v, localPiece (D₀) P ψ μ y t (translate t c.val) v (modulusDivisor c v) =
      ((∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (-e v) * vol μ v 0 : ℝ) : ℂ) * (W : ℂ)⁻¹ *
        (gaussProd hζ S P.ε⁻¹ ψ ((t 0 : K) / (t 1 : K)) c.val *
          (A.φ.onDiagonal ⟨c.val, c.property.2⟩ : ℂ)) := by
  obtain ⟨a, ha, hfin, hinf⟩ := gElt_translate hζ hc ρ hJ s hs hcoeff hTor P y hy hs' t c.val
  set X : K := (t 0 : K) / (t 1 : K) with hXdef
  have hX0 : X ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  -- the four factors of the pieces
  set f1 : FinitePlace K → ℂ := fun v => ((P.ε (a (.inl v)).left : ℂˣ) : ℂ) with hf1
  set f2 : FinitePlace K → ℂ := fun v => if v ∈ S then
    (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v)
      (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c.val)))⁻¹ else 1 with hf2
  set f3 : FinitePlace K → ℝ := fun v => vol μ v ((if v ∈ S then e v else 0) + lElt t v) with hf3
  set f4 : FinitePlace K → ℂ := fun v => if v ∈ divisorPlaces S c.val then
    gaussLocalK hζ S P.ε⁻¹ ψ X c.val v else 1 with hf4
  have hpiece : ∀ v, localPiece (D₀) P ψ μ y t (translate t c.val) v (modulusDivisor c v) =
      f1 v * (f2 v * ((f3 v : ℝ) : ℂ) * f4 v) := fun v =>
    localPiece_modulusDivisor hζ hc ρ hJ s hs hcoeff P ψ μ y t hψ hHaar e hjac hψS hX c
      (fun v => (a (.inl v)).left) hfin v
  -- finiteness of the supports
  have h1fin : (mulSupport f1).Finite := by
    refine ((finite_mulSupport_left (D₀) a).preimage Sum.inl_injective.injOn).subset ?_
    intro v hv
    simp only [Set.mem_preimage, mem_mulSupport]
    intro h
    apply hv
    simp only [hf1, h, map_one, Units.val_one]
  have h2sub : mulSupport f2 ⊆ (S : Set (FinitePlace K)) := by
    intro v hv
    by_contra hvS
    exact hv (by simp only [hf2]; rw [ite_eq_right (fun h => hvS (Finset.mem_coe.mpr h))])
  have h4sub : mulSupport f4 ⊆ (divisorPlaces S c.val : Set (FinitePlace K)) := by
    intro v hv
    by_contra hvD
    exact hv (by simp only [hf4]; rw [ite_eq_right (fun h => hvD (Finset.mem_coe.mpr h))])
  have h3fin : (mulSupport f3).Finite := by
    refine (S.finite_toSet.union
      (principalDivisor (Units.mk0 X hX0)).support.finite_toSet).subset ?_
    intro v hv
    by_contra hvT
    rw [Set.mem_union, not_or, Finset.mem_coe, Finset.mem_coe, Finsupp.notMem_support_iff] at hvT
    apply hv
    have h := KPRankTwoGaussSummability.valuation_eq_exp_principalDivisor (Units.mk0 X hX0) v
    rw [Units.val_mk0, hvT.2, neg_zero, WithZero.exp_zero, hXdef, valuation_ratio_eq,
      ← WithZero.exp_zero, WithZero.exp_inj] at h
    simp only [hf3]
    rw [ite_eq_right hvT.1, zero_add, show lElt t v = 0 by omega, hμO v hvT.1]
  have h3fin' : (mulSupport fun v => ((f3 v : ℝ) : ℂ)).Finite :=
    h3fin.subset (mulSupport_comp_subset Complex.ofReal_one _)
  have h2fin := S.finite_toSet.subset h2sub
  have h4fin := (divisorPlaces S c.val).finite_toSet.subset h4sub
  rw [finprod_congr hpiece, finprod_mul_distrib h1fin ((h2fin.union h3fin').union h4fin |>.subset
      (mulSupport_mul _ _ |>.trans (Set.union_subset_union (mulSupport_mul _ _) subset_rfl))),
    finprod_mul_distrib (h2fin.union h3fin' |>.subset (mulSupport_mul _ _)) h4fin,
    finprod_mul_distrib h2fin h3fin', finprod_eq_prod_of_mulSupport_subset f2 h2sub,
    finprod_eq_prod_of_mulSupport_subset f4 h4sub]
  have hG : ∏ v ∈ divisorPlaces S c.val, f4 v = gaussProd hζ S P.ε⁻¹ ψ X c.val :=
    Finset.prod_congr rfl fun v hv => by simp only [hf4]; rw [ite_eq_left hv]
  have hNS : ∏ v ∈ S, f2 v = ∏ v : ↥S,
      (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v.val)
        (diagLift ((D₀).localCocycle (.inl v.val)) n (mapPlaceUnit (.inl v.val) c.val)))⁻¹ := by
    rw [← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun v _ => by simp only [hf2]; rw [ite_eq_left v.property]
  have hV : (∏ᶠ v, ((f3 v : ℝ) : ℂ)) = ((∏ᶠ v, f3 v : ℝ) : ℂ) :=
    ((Complex.ofRealHom.toMonoidHom.map_finprod h3fin).symm)
  have hVX := finprod_vol_mul_infinite μ t hHaar hμO e
  have hphi := onDiagonal_eq_prod_weight hζ hc ρ hJ s hs hcoeff P A ⟨c.val, c.property.2⟩
  have hinfW := infWeight_translate_mul hζ hc ρ hJ s hs hcoeff hTor P y t hy hs' wInf hwInf c.val
    (fun w => KPRankTwoGaussPrime.mapPlaceUnit_isNthPower c.property.2 (.inr w) trivial)
    (fun w => (a (.inr w)).left) hinf
  rw [Finset.prod_mul_distrib] at hinfW
  have hE : (∏ᶠ v, f1 v) * ∏ w : InfinitePlace K, ((P.ε (a (.inr w)).left : ℂˣ) : ℂ) = 1 :=
    finprod_ε_left hζ hc ρ hJ s hs P.ε ha
  have hVX' : (∏ᶠ v, f3 v) * ∏ w : InfinitePlace K, w X ^ w.mult =
      ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (-e v) * vol μ v 0 := hVX
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod] at hW
  have hXi : ((∏ w : InfinitePlace K, w X ^ w.mult : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun w _ =>
      pow_ne_zero _ (w.pos_iff.mpr hX0).ne')
  rw [hG, hNS, hV, hphi, ← hVX', hW]
  generalize (∏ w : InfinitePlace K, kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
    (wInf w * y t (.inr w) * (wInf w)⁻¹)) = Cw at hinfW hW ⊢
  generalize (∏ w : InfinitePlace K, w X ^ w.mult : ℝ) = Xi at hXi hW ⊢
  generalize (∏ᶠ v, f3 v) = V
  generalize (∏ᶠ v, f1 v) = Ef at hE ⊢
  generalize (∏ w : InfinitePlace K, ((P.ε (a (.inr w)).left : ℂˣ) : ℂ)) = Ei at hE hinfW ⊢
  have hCw : Cw ≠ 0 := fun h => W.ne_zero (by rw [hW, h, zero_mul])
  have hinfW' : infWeight (D₀) P y (translate t c.val) = Ei *
      (∏ w : InfinitePlace K, (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
        (diagLift ((D₀).localCocycle (.inr w)) n (mapPlaceUnit (.inr w) c.val)))⁻¹) * Cw⁻¹ := by
    rw [← hinfW, mul_inv_cancel_right₀ hCw]
  rw [hinfW']
  push_cast
  generalize (∏ w : InfinitePlace K, (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inr w)
    (diagLift ((D₀).localCocycle (.inr w)) n (mapPlaceUnit (.inr w) c.val)))⁻¹) = Ni
  generalize (∏ v : ↥S, (kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v.val)
    (diagLift ((D₀).localCocycle (.inl v.val)) n (mapPlaceUnit (.inl v.val) c.val)))⁻¹) = NS
  generalize gaussProd hζ S P.ε⁻¹ ψ X c.val = G
  calc _ = (Ef * Ei) * ((V : ℂ) * Cw⁻¹ * (G * (NS * Ni))) := by ring
    _ = ((Xi : ℂ) * (Xi : ℂ)⁻¹) * ((V : ℂ) * Cw⁻¹ * (G * (NS * Ni))) := by
        rw [hE, mul_inv_cancel₀ hXi]
    _ = _ := by rw [mul_inv]; ring

end Local

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
