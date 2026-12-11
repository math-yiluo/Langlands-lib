import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionQInvariance

/-! # The terms of the rank-two Whittaker expression and their invariance -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  {S : Finset (FinitePlace K)} (P : SectionData D S)
  (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers) (t : Fin 2 → Kˣ)

/-- The local Jacquet factor at a finite place of the term indexed by `γ`. -/
def jacquetFactor (γ : Fin 2 → Kˣ) (v : FinitePlace K) : ℂ :=
  letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  kpRankTwoWhittakerLocalJacquetIntegral (P.u v) (ψ.compAddMonoidHom (kpAdeleSingle (.inl v)))
    (μ v) (P.F (.inl v)) (y γ (.inl v)) (P.w₀ v) (y t (.inl v))

/-- The archimedean weight of the term indexed by `γ`. -/
def infWeight (γ : Fin 2 → Kˣ) : ℂ :=
  ∏ w : InfinitePlace K, kpRankTwoWhittakerLocalWeight D S P.hB P.ωStar (.inr w) (y γ (.inr w))

/-- The term indexed by `γ` of the rank-two Whittaker expression. -/
def theta (γ : Fin 2 → Kˣ) : ℂ :=
  infWeight D P y γ * ∏' v, jacquetFactor D P ψ μ y t γ v

variable {σ : RationalGL K 2 →* D.cocycle.Extension}
  (hy : ∀ γ, D.coverMap (y γ) = σ (diagonalMatrixUnits K γ))

include hy in
/-- The Jacquet factor transforms by the scale factor. -/
theorem jacquetFactor_mul {q : Fin 2 → Kˣ}
    (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S) (γ : Fin 2 → Kˣ)
    (v : FinitePlace K) :
    jacquetFactor D P ψ μ y t (γ * q) v =
      scaleFactor D P y γ q (.inl v) * jacquetFactor D P ψ μ y t γ v := by
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  unfold jacquetFactor kpRankTwoWhittakerLocalJacquetIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_assoc (y (γ * q) (.inl v)), mul_assoc (y (γ * q) (.inl v)),
    section_y_mul D P y hy hq γ v, mul_assoc (y γ (.inl v)), mul_assoc (y γ (.inl v))]
  ring

include hy in
theorem infWeight_mul {q : Fin 2 → Kˣ}
    (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S) (γ : Fin 2 → Kˣ) :
    infWeight D P y (γ * q) =
      (∏ w : InfinitePlace K, scaleFactor D P y γ q (.inr w)) * infWeight D P y γ := by
  unfold infWeight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => weight_y_mul D P y hy hq γ (.inr w)

include hy in
/-- **Invariance of the terms.** If the Jacquet factors of `γ` are multipliable, then those of
`γ q` are multipliable and the terms of `γ` and `γ q` agree, for `q` in the rational points of the
inducing torus. -/
theorem theta_mul [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (hω : letI := D.adelicTopology; Continuous P.ωStar)
    (hω' : ∀ (t : Fin 2 → Kˣ) (h : kpRankTwoWhittakerAdelicTorus D S),
      (h : D.cocycle.Extension) = σ (diagonalMatrixUnits K t) → P.ωStar h = 1)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    {q : Fin 2 → Kˣ} (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S)
    (γ : Fin 2 → Kˣ) (hm : Multipliable (jacquetFactor D P ψ μ y t γ)) :
    Multipliable (jacquetFactor D P ψ μ y t (γ * q)) ∧
      theta D P ψ μ y t (γ * q) = theta D P ψ μ y t γ := by
  obtain ⟨hfin, hprod⟩ := finprod_scaleFactor D P y hy hω hω' hσ hq γ
  have hfinl : (mulSupport fun v : FinitePlace K => scaleFactor D P y γ q (.inl v)).Finite :=
    hfin.preimage Sum.inl_injective.injOn
  have hfun : jacquetFactor D P ψ μ y t (γ * q) =
      fun v => scaleFactor D P y γ q (.inl v) * jacquetFactor D P ψ μ y t γ v :=
    funext fun v => jacquetFactor_mul D P ψ μ y t hy hq γ v
  obtain ⟨hm', heq⟩ := tprod_mul_of_finite _ _ hfinl hm
  have key : ∏' v, jacquetFactor D P ψ μ y t (γ * q) v =
      (∏ᶠ v : FinitePlace K, scaleFactor D P y γ q (.inl v)) *
        ∏' v, jacquetFactor D P ψ μ y t γ v := by
    rw [hfun]
    exact heq
  refine ⟨hfun ▸ hm', ?_⟩
  have h1 : (∏ᶠ v : FinitePlace K, scaleFactor D P y γ q (.inl v)) *
      ∏ w : InfinitePlace K, scaleFactor D P y γ q (.inr w) = 1 := by
    rw [← finprod_eq_prod_of_fintype (fun w : InfinitePlace K => scaleFactor D P y γ q (.inr w)),
      ← finprod_sum_type _ hfin, hprod]
  unfold theta
  rw [infWeight_mul D P y hy hq γ, key]
  calc (∏ w : InfinitePlace K, scaleFactor D P y γ q (.inr w)) * infWeight D P y γ *
        ((∏ᶠ v : FinitePlace K, scaleFactor D P y γ q (.inl v)) *
          ∏' v, jacquetFactor D P ψ μ y t γ v)
      = ((∏ᶠ v : FinitePlace K, scaleFactor D P y γ q (.inl v)) *
          ∏ w : InfinitePlace K, scaleFactor D P y γ q (.inr w)) *
          (infWeight D P y γ * ∏' v, jacquetFactor D P ψ μ y t γ v) := by ring
    _ = _ := by rw [h1, one_mul]

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
