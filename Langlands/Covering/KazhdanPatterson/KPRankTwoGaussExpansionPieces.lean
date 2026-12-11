import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionTheta

/-! # The local pieces of the Euler expansion of the rank-two Whittaker terms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

section Linear

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] (μ : Measure F)

theorem shellPiece_const_mul (c : ℂ) (f : F → ℂ) (c₀ : ℂ) (l k : ℤ) :
    shellPiece μ (fun x => c * f x) (c * c₀) l k = c * shellPiece μ f c₀ l k := by
  unfold shellPiece
  split_ifs
  · ring
  · ring
  · rw [integral_const_mul]
  · ring

end Linear

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  {S : Finset (FinitePlace K)} (P : SectionData D S)
  (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers) (t : Fin 2 → Kˣ)

/-- The element `g_v = y(γ)_v · w₀ y(t)_v w₀⁻¹` at a finite place. -/
def gElt (γ : Fin 2 → Kˣ) (v : FinitePlace K) : (D.localCocycle (.inl v)).Extension :=
  y γ (.inl v) * (P.w₀ v * y t (.inl v) * (P.w₀ v)⁻¹)

/-- The local parameter `t₁ / t₀` at a finite place. -/
def rElt (v : FinitePlace K) : placeCompletion K (.inl v) :=
  algebraMap K (placeCompletion K (.inl v)) ((t 1 : K) * ((t 0)⁻¹ : Kˣ))

/-- The order of `X = t₀ / t₁` at a finite place. -/
def lElt (v : FinitePlace K) : ℤ :=
  WithZero.log (v.valuation K ((t 1 : K) * ((t 0)⁻¹ : Kˣ)))

theorem rElt_eq (v : FinitePlace K) :
    rElt t v = ((KPRankTwoGaussFactor.mapPlaceUnit (.inl v) (t 1) : (placeCompletion K (.inl v))ˣ) :
      placeCompletion K (.inl v)) * (((KPRankTwoGaussFactor.mapPlaceUnit (.inl v) (t 0))⁻¹ :
        (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) := by
  rw [rElt, map_mul]
  rfl

theorem ord_rElt (v : FinitePlace K) :
    FML.ord (placeCompletion K (.inl v)) (rElt t v) = ((-lElt t v : ℤ) : WithTop ℤ) := by
  have h0 : (t 1 : K) * ((t 0)⁻¹ : Kˣ) ≠ 0 := mul_ne_zero (t 1).ne_zero (t 0)⁻¹.ne_zero
  rw [rElt, ord_algebraMap' v h0, lElt]

open Classical in
/-- The local pieces of the Euler expansion of the term indexed by `γ`: at a place of `S` the
whole Jacquet factor in degree zero, outside `S` the lattice term in degree zero and the shell
integrals in positive degrees. -/
def localPiece (γ : Fin 2 → Kˣ) (v : FinitePlace K) (k : ℤ) : ℂ :=
  letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  if v ∈ S then (if k = 0 then jacquetFactor D P ψ μ y t γ v else 0)
  else shellPiece (μ v) (fun x => localAddChar ψ v (-x) *
      P.F (.inl v) (gElt D P y t γ v * P.w₀ v * P.u v (Multiplicative.ofAdd (x * rElt t v))))
    (P.F (.inl v) (gElt D P y t γ v)) (lElt t v) k

variable {σ : RationalGL K 2 →* D.cocycle.Extension}
  (hy : ∀ γ, D.coverMap (y γ) = σ (diagonalMatrixUnits K γ))

include hy in
/-- The pieces transform by the scale factor. -/
theorem localPiece_mul {q : Fin 2 → Kˣ}
    (hq : σ (diagonalMatrixUnits K q) ∈ kpRankTwoWhittakerAdelicTorus D S) (γ : Fin 2 → Kˣ)
    (v : FinitePlace K) (k : ℤ) :
    localPiece D P ψ μ y t (γ * q) v k = scaleFactor D P y γ q (.inl v) * localPiece D P ψ μ y t γ v k := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have hF : ∀ X, P.F (.inl v) (gElt D P y t (γ * q) v * X) =
      scaleFactor D P y γ q (.inl v) * P.F (.inl v) (gElt D P y t γ v * X) := by
    intro X
    rw [gElt, gElt, mul_assoc, mul_assoc (y γ (.inl v)), section_y_mul D P y hy hq γ v]
  unfold localPiece
  split_ifs with hv hk
  · exact jacquetFactor_mul D P ψ μ y t hy hq γ v
  · ring
  · have h0 : P.F (.inl v) (gElt D P y t (γ * q) v) =
        scaleFactor D P y γ q (.inl v) * P.F (.inl v) (gElt D P y t γ v) := by
      simpa using hF 1
    rw [h0, ← shellPiece_const_mul]
    congr 1
    funext x
    rw [mul_assoc (gElt D P y t (γ * q) v), hF, mul_assoc (gElt D P y t γ v)]
    ring

/-- **The Jacquet factor outside `S` as the sum of its pieces.** -/
theorem jacquetFactor_eq_tsum_localPiece {v : FinitePlace K} (hv : v ∉ S)
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _; (μ v).IsAddHaarMeasure)
    (ht' : projection (D.localCocycle (.inl v)) (y t (.inl v)) =
      diagonalMatrixUnits _ (fun i => KPRankTwoGaussFactor.mapPlaceUnit (.inl v) (t i)))
    (γ : Fin 2 → Kˣ) {s : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hg : projection (D.localCocycle (.inl v)) (gElt D P y t γ v) = diagonalMatrixUnits _ s)
    (hcomm : ∀ b : (placeCompletion K (.inl v))ˣ,
      0 < FML.ord (placeCompletion K (.inl v)) ((b : placeCompletion K (.inl v)) - 1) →
      ⁅gElt D P y t γ v, sectionMap (D.localCocycle (.inl v))
        (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = 1)
    (hsum : letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      Summable fun m : ℕ => ∫ x in ordShell (lElt t v - 1 - m),
        ‖P.F (.inl v) (gElt D P y t γ v * P.w₀ v * P.u v (Multiplicative.ofAdd (x * rElt t v)))‖
          ∂(μ v)) :
    jacquetFactor D P ψ μ y t γ v = ∑' k, localPiece D P ψ μ y t γ v k := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar
  unfold localPiece
  simp only [hv, ite_false]
  rw [rElt_eq] at hsum ⊢
  have hl := ord_rElt t v
  rw [rElt_eq] at hl
  exact jacquetIntegral_eq_tsum D S P.L P.hB P.ωStar P.ε P.F P.hε P.hFtorus P.hFright P.u P.hu
    P.w₀ P.hw₀ P.hFunip ψ P.hL hv (P.hw₀L v hv) hψ (μ v) (y γ (.inl v)) (y t (.inl v))
    (gElt D P y t γ v) rfl ht' hg hl hcomm hsum

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
