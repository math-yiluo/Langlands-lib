import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionSupport

/-! # The Euler expansion of the rank-two Whittaker terms over a fibre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit divisorPlaces)
open KPRankTwoGaussSummability (modulusDivisor modulusDivisor_apply)
open HeckeDivisor (principalDivisor)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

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

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)

section Summability

include hcoeff in
/-- **Absolute summability of the pieces at one place.** At `v ∉ S`, if `g_v = ζ f_v(c)⁻¹`, the
pieces of all degrees are absolutely summable. -/
theorem summable_norm_localPiece (A : ArithData (D₀) P)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∉ S) (ζ : rootsOfUnity n K)
    (cu : (placeCompletion K (.inl v))ˣ) {e₀ : ℤ}
    (hcord : FML.ord (placeCompletion K (.inl v)) (cu : placeCompletion K (.inl v)) =
      ((e₀ : ℤ) : WithTop ℤ))
    (hgE : gElt (D₀) P y t γ v = inl _ ζ * (diagLift ((D₀).localCocycle (.inl v)) n cu)⁻¹) :
    Summable fun k : ℤ => ‖localPiece (D₀) P ψ μ y t γ v k‖ := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar v
  have hN := summable_shell_norm_diagLift hζ hc ρ hJ s hs hcoeff S P.L P.hB P.ωStar P.ε P.F P.hε
    P.hFtorus P.hFright P.u P.hu P.w₀ P.hw₀ P.hL P.hεinj P.hF1 A.hle A.hext A.hχ A.φ A.hφ A.hσ hv
    (P.hw₀L v hv) ζ cu hcord A.hσ1 P.hFunip (μ v) (ord_rElt t v)
  have hpos : ∀ m : ℕ, ‖localPiece (D₀) P ψ μ y t γ v ((m : ℤ) + 1)‖ ≤
      ∫ x in ordShell (lElt t v - 1 - m), ‖P.F (.inl v) (inl _ ζ *
        (diagLift ((D₀).localCocycle (.inl v)) n cu)⁻¹ * P.w₀ v *
          P.u v (Multiplicative.ofAdd (x * rElt t v)))‖ ∂(μ v) := by
    intro m
    unfold localPiece
    simp only [hv, ite_false]
    unfold shellPiece
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show lElt t v - ((m : ℤ) + 1) = lElt t v - 1 - m by ring]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [norm_mul, norm_localAddChar, one_mul, hgE]
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hN
    have h := hpos m
    simp only [Nat.cast_add, Nat.cast_one]
    exact h
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    have hm0 : m ≠ 0 := by simpa using hm
    unfold localPiece
    simp only [hv, ite_false]
    unfold shellPiece
    rw [ite_eq_right (by omega), ite_eq_right (by omega), norm_zero]

omit [NeZero n] in
theorem lElt_eq_zero_of_principalDivisor {v : FinitePlace K}
    (h : principalDivisor (Units.mk0 ((t 0 : K) / (t 1 : K))
      (div_ne_zero (t 0).ne_zero (t 1).ne_zero)) v = 0) : lElt t v = 0 := by
  have h1 := KPRankTwoGaussSummability.valuation_eq_exp_principalDivisor
    (Units.mk0 ((t 0 : K) / (t 1 : K)) (div_ne_zero (t 0).ne_zero (t 1).ne_zero)) v
  rw [Units.val_mk0, h, neg_zero, valuation_ratio_eq, WithZero.exp_inj] at h1
  omega

omit [NeZero n] in
theorem valuation_modulus_eq_one (c : KPGaussModulus K S n) {v : FinitePlace K} (hv : v ∉ S)
    (hvD : v ∉ divisorPlaces S c.val) : v.valuation K (c.val : K) = 1 :=
  le_antisymm (c.property.1 v hv)
    (not_lt.mp fun h => hvD (KPRankTwoGaussFactor.mem_divisorPlaces.mpr ⟨hv, h⟩))

include hcoeff hTor in
/-- **Joint absolute summability of the pieces of a translate.** For a modulus `c`, the pieces of
nonzero degree of `γ_c` are absolutely summable over all finite places and degrees: at the good
places only the degree one survives, of size at most `q_v^{-σ(φ)}`. -/
theorem summable_pieces_translate (A : ArithData (D₀) P)
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (hμO : ∀ v ∉ S, vol μ v 0 = 1)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (c : KPGaussModulus K S n) :
    Summable fun p : FinitePlace K × ℤ => if p.2 = 0 then (0 : ℝ) else
      ‖localPiece (D₀) P ψ μ y t (translate t c.val) p.1 p.2‖ := by
  classical
  obtain ⟨a, -, hfin, -⟩ := gElt_translate hζ hc ρ hJ s hs hcoeff hTor P y hy hs' t c.val
  set γ := translate t c.val
  set f : FinitePlace K × ℤ → ℝ := fun p => if p.2 = 0 then (0 : ℝ) else
    ‖localPiece (D₀) P ψ μ y t γ p.1 p.2‖ with hfdef
  have hf0 : 0 ≤ f := fun p => by
    simp only [hfdef]
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hcord : ∀ v : FinitePlace K, FML.ord (placeCompletion K (.inl v))
      ((mapPlaceUnit (.inl v) c.val : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) =
        ((principalDivisor c.val v : ℤ) : WithTop ℤ) := fun v => ord_mapPlaceUnit v c.val
  -- pieces of nonzero degree vanish at the places of `S`
  have hSzero : ∀ v ∈ S, ∀ k, f (v, k) = 0 := by
    intro v hv k
    simp only [hfdef]
    split_ifs with hk
    · rfl
    · unfold localPiece
      rw [ite_eq_left hv, ite_eq_right hk, norm_zero]
  have hnegzero : ∀ v, ∀ k < 0, f (v, k) = 0 := by
    intro v k hk
    simp only [hfdef]
    rw [ite_eq_right (by omega)]
    by_cases hv : v ∈ S
    · unfold localPiece
      rw [ite_eq_left hv, ite_eq_right (by omega), norm_zero]
    · unfold localPiece
      simp only [hv, ite_false]
      unfold shellPiece
      rw [ite_eq_right (by omega), ite_eq_right (by omega), norm_zero]
  refine (summable_prod_of_nonneg hf0).mpr ⟨fun v => ?_, ?_⟩
  · by_cases hv : v ∈ S
    · simp only [hSzero v hv]
      exact summable_zero
    · refine Summable.of_nonneg_of_le (fun k => hf0 (v, k)) (fun k => ?_)
        (summable_norm_localPiece hζ hc ρ hJ s hs hcoeff P ψ μ y t A hHaar γ hv
          (a (.inl v)).left _ (hcord v) (hfin v))
      simp only [hfdef]
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
  · set X : K := (t 0 : K) / (t 1 : K)
    have hX0 : X ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
    set Bad : Finset (FinitePlace K) :=
      S ∪ divisorPlaces S c.val ∪ (principalDivisor (Units.mk0 X hX0)).support with hBad
    have hgood : ∀ v ∉ Bad, ∑' k, f (v, k) ≤
        ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 : ℤ))) ^ A.σφ := by
      intro v hvB
      simp only [hBad, Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hvB
      obtain ⟨⟨hvS, hvD⟩, hvX⟩ := hvB
      have hl : lElt t v = 0 := lElt_eq_zero_of_principalDivisor t hvX
      have hcv := valuation_modulus_eq_one c hvS hvD
      have hsingle : ∑' k, f (v, k) = f (v, 1) := by
        refine tsum_eq_single 1 fun k hk => ?_
        rcases lt_trichotomy k 1 with hk1 | rfl | hk1
        · rcases lt_or_eq_of_le (show k ≤ 0 by omega) with hk0 | rfl
          · exact hnegzero v k hk0
          · simp [hfdef]
        · exact absurd rfl hk
        · simp only [hfdef]
          rw [ite_eq_right (by omega), localPiece_eq_zero_of_two_le hζ hc ρ hJ s hs hcoeff P ψ μ y t
            hψ hHaar γ hvS hl (a (.inl v)).left c.val (hfin v) (by omega), norm_zero]
      rw [hsingle]
      simp only [hfdef, one_ne_zero, ite_false]
      have h := norm_localPiece_one_le hζ hc ρ hJ s hs hcoeff P ψ μ y t A hψ hHaar γ hvS hl
        (a (.inl v)).left c.val hcv (hfin v)
      rwa [hμO v hvS, mul_one] at h
    set g : FinitePlace K → ℝ := fun v =>
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 : ℤ))) ^ A.σφ +
        (if v ∈ Bad then ∑' k, f (v, k) else 0)
    have hgsum : Summable g := by
      refine Summable.add ?_ (summable_of_ne_finset_zero (s := Bad) fun v hv => by
        simp only [ite_eq_right hv])
      refine (HeckeEulerProduct.summable_absNorm_rpow (K := K) A.hσ1).congr fun v => ?_
      have hq : (0 : ℝ) ≤ Ideal.absNorm v.asIdeal := Nat.cast_nonneg _
      rw [zpow_neg_one, Real.inv_rpow hq, Real.rpow_neg hq]
    refine Summable.of_nonneg_of_le (fun v => tsum_nonneg fun k => hf0 (v, k)) (fun v => ?_)
      hgsum
    have hq0 : (0 : ℝ) ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 : ℤ))) ^ A.σφ :=
      Real.rpow_nonneg (zpow_nonneg (Nat.cast_nonneg _) _) _
    by_cases hvB : v ∈ Bad
    · simp only [g, ite_eq_left hvB]
      linarith
    · simp only [g, ite_eq_right hvB, add_zero]
      exact hgood v hvB

end Summability

section EulerProduct

open Langlands.Global.DivisorEulerProduct (coefficient hasProd_tsum)

include hcoeff hTor in
/-- **The Euler product of a translate.** For a modulus `c`, there is a finite set `S₀` of places
outside of which the pieces of degree zero of `γ_c` are `1`, and the local Jacquet factors of
`γ_c` have as product the sum over all divisors of the coefficients built from the pieces. -/
theorem hasProd_jacquetFactor_translate (A : ArithData (D₀) P)
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (hμO : ∀ v ∉ S, vol μ v 0 = 1)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (c : KPGaussModulus K S n) :
    ∃ S₀ : Finset (FinitePlace K), S ⊆ S₀ ∧
      (∀ v ∉ S₀, localPiece (D₀) P ψ μ y t (translate t c.val) v 0 = 1) ∧
      HasProd (jacquetFactor (D₀) P ψ μ y t (translate t c.val))
        (∑' d, coefficient S₀ (localPiece (D₀) P ψ μ y t (translate t c.val)) d) := by
  classical
  obtain ⟨a, -, hfin, -⟩ := gElt_translate hζ hc ρ hJ s hs hcoeff hTor P y hy hs' t c.val
  set γ := translate t c.val
  set X : K := (t 0 : K) / (t 1 : K)
  have hX0 : X ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  have hζfin : (mulSupport fun v : FinitePlace K => (a (.inl v)).left).Finite :=
    (finite_mulSupport_left (D₀) a).preimage Sum.inl_injective.injOn
  set S₀ : Finset (FinitePlace K) := S ∪ divisorPlaces S c.val ∪
    (principalDivisor (Units.mk0 X hX0)).support ∪ hζfin.toFinset with hS₀
  have hzero : ∀ v ∉ S₀, localPiece (D₀) P ψ μ y t γ v 0 = 1 := by
    intro v hv
    simp only [hS₀, Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not,
      Set.Finite.mem_toFinset, mem_mulSupport] at hv
    obtain ⟨⟨⟨hvS, hvD⟩, hvX⟩, hvζ⟩ := hv
    have hl := lElt_eq_zero_of_principalDivisor t hvX
    have hXv : v.valuation K X = WithZero.exp (-((0 : ℕ) : ℤ)) := by
      rw [valuation_ratio_eq, hl]
      rfl
    rw [localPiece_zero_of_unit hζ hc ρ hJ s hs P ψ μ y t γ hvS (a (.inl v)).left c.val (hfin v)
      (valuation_modulus_eq_one c hvS hvD) hXv, hvζ, map_one, Units.val_one, one_mul]
    have h := hμO v hvS
    unfold vol at h
    rw [Nat.cast_zero, h, Complex.ofReal_one]
  refine ⟨S₀, fun v hv => by simp [hS₀, hv], hzero, ?_⟩
  have hp := hasProd_tsum S₀ (localPiece (D₀) P ψ μ y t γ) hzero
    (summable_pieces_translate hζ hc ρ hJ s hs hcoeff hTor P ψ μ y t A hψ hHaar hμO hy hs' c)
  convert hp using 1
  funext v
  by_cases hv : v ∈ S
  · rw [tsum_eq_single 0 fun k hk => by unfold localPiece; rw [ite_eq_left hv, ite_eq_right hk]]
    unfold localPiece
    rw [ite_eq_left hv, ite_eq_left rfl]
  · exact jacquetFactor_translate_eq_tsum hζ hc ρ hJ s hs hcoeff hTor P A ψ hψ μ hHaar y hy hs' t
      c.val hv

end EulerProduct

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
