import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalCover
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalWeight
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Covering.KazhdanPatterson.KPAdelicPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement

/-! # The local weight on the power coroot words and the root-power Hecke character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Langlands.ClassFieldTheory.Global (exponentMod localPowers)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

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

local notation "D" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

/-- The power coroot words lie in the local inducing torus. -/
theorem coroot_pow_mem_localTorus (S : Finset (FinitePlace K)) (v : NumberFieldPlace K)
    (a : (placeCompletion K v)ˣ) :
    coroot hζ hc ρ hJ s hs v (a ^ n) ∈ kpRankTwoWhittakerLocalTorus (D) S v := by
  rw [mem_localTorus_iff (D) S v]
  refine ⟨![a ^ n, (a ^ n)⁻¹], ?_,
    projection_coroot _ n (degree_ne_zero v) coefficient_pow (a ^ n)⟩
  rcases v with v | w
  · by_cases hv : v ∈ S
    · rw [mem_coordinates_inl_of_mem S hv]
      refine ⟨Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a, ?_⟩
      change (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) ^ n =
        Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (a ^ n)
      exact (map_pow _ a n).symm
    · rw [mem_coordinates_inl_of_not_mem S hv]
      have hpow : ∀ z : Multiplicative (ZMod n), z ^ n = 1 := fun z => by
        have h := pow_card_eq_one (G := Multiplicative (ZMod n)) (x := z)
        rwa [Fintype.card_multiplicative, ZMod.card] at h
      intro i
      fin_cases i
      · change exponentMod v n (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
          (a ^ n)) = 1
        exact (congrArg (exponentMod v n) (map_pow _ a n)).trans ((map_pow _ _ n).trans (hpow _))
      · change exponentMod v n (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
          (a ^ n)⁻¹) = 1
        refine (congrArg (exponentMod v n) ((map_inv _ (a ^ n)).trans
          (congrArg _ (map_pow _ a n)))).trans ?_
        rw [map_inv, map_pow, hpow, inv_one]
  · exact mem_coordinates_inr S w _

theorem coroot_one (w : NumberFieldPlace K) : coroot hζ hc ρ hJ s hs w 1 = 1 :=
  weylWord_one_mul_neg_one _ n (degree_ne_zero w) coefficient_pow

open Classical in
/-- The half modulus at the image of a power coroot word is the `n`-th power of the idele norm. -/
theorem borelHalfModulus_coroot_pow (v : NumberFieldPlace K) (a : (placeCompletion K v)ˣ)
    (hB : (D).localEmbedding v (coroot hζ hc ρ hJ s hs v (a ^ n)) ∈
      borelPreimage (kpNumberFieldAdelicProjection (D))) :
    (borelHalfModulus (kpNumberFieldAdelicProjection (D)) ⟨_, hB⟩ : ℂ) =
      ((((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion v a) : ℝ≥0) : ℝ) : ℂ)) ^ n := by
  have hproj := projection_coroot ((D).localCocycle v) n (degree_ne_zero v) coefficient_pow (a ^ n)
  have hx : ((coroot hζ hc ρ hJ s hs v (a ^ n)).right : Matrix (Fin 2) (Fin 2) (placeCompletion K v)) =
      Matrix.diagonal fun i => ((![a ^ n, (a ^ n)⁻¹] i : (placeCompletion K v)ˣ) :
        placeCompletion K v) := by
    have h := congrArg (fun g : GeneralLinear 2 (placeCompletion K v) =>
      (g : Matrix (Fin 2) (Fin 2) (placeCompletion K v))) hproj
    simp only [diagonalMatrixUnits_val] at h
    exact h
  have hp := kpNumberFieldAdelicProjection_localEmbedding_of_diagonal (D) v _ _ hx
  rw [borelHalfModulus_of_map_eq_diagonal hB hp]
  set N : ℝ := ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion v a) : ℝ≥0) : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion v a)).ne_zero)
  have h0 : ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion v
      ((![a ^ n, (a ^ n)⁻¹] : Fin 2 → (placeCompletion K v)ˣ) 0)) : ℝ≥0) : ℝ) = N ^ n := by
    simp only [Matrix.cons_val_zero, map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow, hN]
  have h1 : ((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion v
      ((![a ^ n, (a ^ n)⁻¹] : Fin 2 → (placeCompletion K v)ˣ) 1)) : ℝ≥0) : ℝ) = (N ^ n)⁻¹ := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, map_inv, map_pow,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, NNReal.coe_inv, NNReal.coe_pow, hN]
  rw [Fin.prod_univ_two, h0, h1]
  have hr0 : PrimitiveAdelicHeight.borelRho 2 0 = 1 / 2 := by
    simp [PrimitiveAdelicHeight.borelRho]; norm_num
  have hr1 : PrimitiveAdelicHeight.borelRho 2 1 = -(1 / 2) := by
    simp [PrimitiveAdelicHeight.borelRho]; norm_num
  have hNn : 0 < N ^ n := pow_pos hNpos n
  rw [hr0, hr1, Real.rpow_neg (inv_nonneg.mpr hNn.le), Real.inv_rpow hNn.le, inv_inv,
    ← Real.rpow_add hNn, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  push_cast
  ring

include hcoeff in
/-- **The local weight at a power coroot word.** If `ω_*` extends `ω` and `χ` is the
root-power Hecke character `ω_α^n`, then at every place the local weight of the coroot word of
`aⁿ` is `χ` at the one-place idele of `a` times the `n`-th power of its idele norm. -/
theorem weight_coroot_pow (S : Finset (FinitePlace K))
    (hB : kpRankTwoWhittakerAdelicTorus (D) S ≤ borelPreimage (kpNumberFieldAdelicProjection (D)))
    (ωStar : kpRankTwoWhittakerAdelicTorus (D) S →* ℂˣ) {ω : kpPowerCenterPreimage (D) 0 →* ℂˣ}
    (hle : kpPowerCenterPreimage (D) 0 ≤ kpRankTwoWhittakerAdelicTorus (D) S)
    (hext : ∀ m : kpPowerCenterPreimage (D) 0, ωStar ⟨m, hle m.2⟩ = ω m)
    {χ : HeckeCharacter K} (hχ : IsKPRootPowerHeckeCharacter (D) 0 ω 0 1 χ)
    (v : NumberFieldPlace K) (a : (placeCompletion K v)ˣ) :
    kpRankTwoWhittakerLocalWeight (D) S hB ωStar v (coroot hζ hc ρ hJ s hs v (a ^ n)) =
      (χ.onIdeles (kpPlaceIdeleInclusion v a) : ℂ) *
        ((((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion v a) : ℝ≥0) : ℝ) : ℂ)) ^ n := by
  have hmem := coroot_pow_mem_localTorus hζ hc ρ hJ s hs S v a
  rw [weight_of_mem' (D) S hB ωStar hmem]
  congr 1
  · classical
    set pc := kpAdelicPowerCoroot (D) 0 fin2_zero_ne_one (kpPlaceIdeleInclusion v a)
    have hval : ((kpLocalSubgroupEmbedding (D) (kpRankTwoWhittakerLocalTorus (D) S) v
        ⟨_, hmem⟩ : kpRankTwoWhittakerAdelicTorus (D) S) : (D).cocycle.Extension) =
        (pc : (D).cocycle.Extension) := by
      change (D).localEmbedding v (coroot hζ hc ρ hJ s hs v (a ^ n)) =
        kpAdelicCorootLift (D) fin2_zero_ne_one (kpPlaceIdeleInclusion v a ^ n)
      rw [← map_pow, kpAdelicCorootLift_placeIdeleInclusion (D) coefficient_pow fin2_zero_ne_one
        (coroot_one hζ hc ρ hJ s hs) v (a ^ n)]
    have h1 : (kpLocalSubgroupEmbedding (D) (kpRankTwoWhittakerLocalTorus (D) S) v ⟨_, hmem⟩ :
        kpRankTwoWhittakerAdelicTorus (D) S) = ⟨_, hle pc.2⟩ := Subtype.ext hval
    have h2 : ωStar (kpLocalSubgroupEmbedding (D) (kpRankTwoWhittakerLocalTorus (D) S) v
        ⟨_, hmem⟩) = ω pc := (congrArg ωStar h1).trans (hext pc)
    have hl := WeilHilbertSymbol.kpAdelicPowerLiftComparison hζ 0 hc ρ hJ s hs hcoeff
      fin2_zero_ne_one (kpPlaceIdeleInclusion v a)
    have ho := hχ.onIdeles_eq (D) 0 coefficient_pow (kpPlaceIdeleInclusion v a)
    rw [h2, ho, hl]
  · exact borelHalfModulus_coroot_pow hζ hc ρ hJ s hs v a _

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
