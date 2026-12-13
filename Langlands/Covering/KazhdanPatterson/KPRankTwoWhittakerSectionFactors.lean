import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerSections

/-! # A common finite factor for the rational torus sums -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Global Langlands.Covering.GenuineAutomorphic
open NumberField (IsTotallyComplex)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "Place" => NumberField.InfinitePlace K
local notation "G" => Langlands.GeneralLinear 2 ℂ
variable {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

local notation "p" => kpNumberFieldAdelicProjection D
open Langlands.Archimedean KPRankTwoGaussExpansion

variable {S : Finset (Global.FinitePlace K)}
local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "T" => kpRankTwoWhittakerLocalTorus D S
local notation "E" => D.cocycle.Extension
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open RestrictedProductCocycleData

omit [IsTotallyComplex K] [∀ v, TopologicalSpace (D.localCocycle v).Extension] in
/-- At infinity any representative of a rational diagonal times a finite
argument belongs to the local inducing torus. -/
theorem kpRankTwoWhittaker_mem_inr_of_coverMap
    {σ : RationalGL K 2 →* D.cocycle.Extension} (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K 2 γ)
    (t : Fin 2 → Kˣ) (g : kpFiniteAdelicCover D) (b : D.RestrictedLocalCovers)
    (hb : D.coverMap b = σ (diagonalMatrixUnits K t) * g.val) (w : Place) :
    b (.inr w) ∈ T (.inr w) := by
  have hg : kpAdelicGLEval 2 (.inr w) (p g.val) = 1 := by
    rw [← (kpAdelicGLEval 2 (Sum.inr w)).map_one]
    apply Units.ext
    ext i l
    simp only [kpAdelicGLEval_apply_val]
    have he : AdelicGL.infinite K 2 (p g.val) = 1 := g.property
    rw [← (AdelicGL.infinite K 2).map_one] at he
    exact congrArg (fun x : InfiniteAdelicGL K 2 => x i l w) he
  have hp := kpAdelicGLEval_projection_coverMap D b (.inr w)
  rw [hb, map_mul, map_mul, hg, mul_one, hσ, kpAdelicGLEval_rational_diagonalMatrixUnits] at hp
  exact (mem_localTorus_iff D S _ _).mpr ⟨_, mem_coordinates_inr S w _, hp.symm⟩

set_option maxHeartbeats 1600000 in
/-- Varying the archimedean principal series vectors leaves a single common
finite factor in the rational torus sum. -/
theorem exists_kpRankTwoWhittakerFiniteFactor
    {σ : RationalGL K 2 →* D.cocycle.Extension} (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K 2 γ)
    (ε : rootsOfUnity n K →* ℂˣ) (hB : H ≤ borelPreimage p) (ωStar : H →* ℂˣ)
    (hε : ∀ (a : rootsOfUnity n K) (h : inl D.cocycle a ∈ H), ωStar ⟨_, h⟩ = ε a)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (hle : kpPowerCenterPreimage D 0 ≤ H)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = ω m)
    {k : Place → Fin 2 → ℤ} {s : Place → Fin 2 → ℂ}
    (hdiag : ∀ w (d : Fin 2 → ℂˣ),
      (ω (kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex w)
        ((D.localEmbedding (.inr w)).comp (j w)) (hj.rankTwo_projection D w) d) : ℂ) =
        ∏ i, kpComplexCharacter (k w i) (s w i) (d i))
    (F : ∀ v : V, (D.localCocycle v).Extension → ℂ) (B : Finset V) :
    ∃ C : kpFiniteAdelicCover D → ℂ, ∀ (A : Place → G → ℂ),
      (∀ w, A w ∈ principalSeries ℂ 2 (kpComplexCharacterFamily (k w) (s w))) →
      let P := kpRankTwoWhittakerProductFactors D j ε F A
      (∀ v ∉ B, ∀ k ∈ D.liftedLevel v, P v k = 1) →
      ∀ f₀ f : E → ℂ,
        (∀ g : E, f₀ g = ∑' t : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ,
          f (σ (diagonalMatrixUnits K (Quotient.out t)) * g)) →
        (∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, P v (x v)) →
        IsKPComplexSectionFactorization D j f₀ C A := by
  choose b hb using fun (t : Fin 2 → Kˣ) (g : kpFiniteAdelicCover D) =>
    D.coverMap_surjective (σ (diagonalMatrixUnits K t) * g.val)
  let W := kpRankTwoWhittakerLocalWeight D S hB ωStar
  let c (t : Fin 2 → Kˣ) (g : kpFiniteAdelicCover D) :=
    (∏ᶠ v : Global.FinitePlace K, F (.inl v) (b t g (.inl v))) *
      ∏ w : Place, W (.inr w) (b t g (.inr w))
  refine ⟨fun g => ∑' t : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ, c t.out g, ?_⟩
  intro A hA P hP f₀ f hsum hf g x
  rw [hsum, ← tsum_mul_right]
  refine tsum_congr fun q => ?_
  let t := Quotient.out q
  rw [← mul_assoc, ← hb t g, ← coverMap_kpComplexLiftFamily_apply D j, ← map_mul, hf,
    finprod_sum_type _ (finite_mulSupport_of_eq_one_off P B.finite_toSet hP _)]
  simp only [RestrictedProduct.mul_apply, kpComplexLiftFamily_inl, mul_one, kpComplexLiftFamily_inr]
  unfold c
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  rw [← finprod_eq_prod_of_fintype]
  apply finprod_congr
  intro w
  have hm := kpRankTwoWhittaker_mem_inr_of_coverMap D (S := S) hσ t g (b t g) (hb t g) w
  have he := kpGenuineExtension_rankTwo_torus_mul D hj ε hB ωStar hε ω hle hω w (hdiag w)
    (hA w) ⟨_, hm⟩ (j w (x w))
  rw [← weight_of_mem D S hB ωStar hm, kpGenuineExtension_splitting ε (j := j w) (hj w).2] at he
  exact he

end Langlands.KazhdanPatterson
