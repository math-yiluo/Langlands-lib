import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionHecke

/-! # Vanishing of the local Jacquet factors under a translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit)

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  {S : Finset (FinitePlace K)} (P : SectionData D S)
  (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (KTheory.placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers) (t : Fin 2 → Kˣ)

/-- **Vanishing by translation.** If `ψ_v(y₀) ≠ 1` and the unipotent element `u(y₀ t₁ / t₀)` lies
in the local level, then the local Jacquet factor at `v` of every term vanishes: its integrand is
multiplied by `ψ_v(-y₀)` under the translation by `y₀`. -/
theorem jacquetFactor_eq_zero_of_translate
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    {v : FinitePlace K}
    (ht' : projection (D.localCocycle (.inl v)) (y t (.inl v)) =
      diagonalMatrixUnits _ (fun i => mapPlaceUnit (.inl v) (t i)))
    (y₀ : KTheory.placeCompletion K (.inl v)) (hψy₀ : localAddChar ψ v y₀ ≠ 1)
    (hlev : P.u v (Multiplicative.ofAdd (y₀ * rElt t v)) ∈
      KPRankTwoWhittakerLevels.localLevel D P.L v)
    (γ : Fin 2 → Kˣ) : jacquetFactor D P ψ μ y t γ v = 0 := by
  let _ : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (KTheory.placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar v
  set I : KTheory.placeCompletion K (.inl v) → ℂ := fun x =>
    ((ψ.compAddMonoidHom (kpAdeleSingle (.inl v)) (-x) : Circle) : ℂ) *
      P.F (.inl v) (y γ (.inl v) * P.w₀ v * P.u v (Multiplicative.ofAdd x) * y t (.inl v))
    with hIdef
  have hr : ∀ x : KTheory.placeCompletion K (.inl v),
      x * ((mapPlaceUnit (.inl v) (t 1) : (KTheory.placeCompletion K (.inl v))ˣ) :
        KTheory.placeCompletion K (.inl v)) *
        (((mapPlaceUnit (.inl v) (t 0))⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ) :
          KTheory.placeCompletion K (.inl v)) = x * rElt t v := by
    intro x
    rw [rElt_eq, mul_assoc]
  have hF : ∀ x, P.F (.inl v) (y γ (.inl v) * P.w₀ v * P.u v (Multiplicative.ofAdd (x + y₀)) *
      y t (.inl v)) = P.F (.inl v) (y γ (.inl v) * P.w₀ v * P.u v (Multiplicative.ofAdd x) *
        y t (.inl v)) := by
    intro x
    rw [jacquet_integrand_eq D P.u P.hu P.w₀ _ _ ht' (x + y₀),
      jacquet_integrand_eq D P.u P.hu P.w₀ _ _ ht' x, hr, hr, add_mul, ofAdd_add, map_mul,
      ← mul_assoc]
    exact P.hFright v _ hlev _
  have htrans : ∀ x, I (x + y₀) = localAddChar ψ v (-y₀) * I x := by
    intro x
    simp only [hIdef]
    rw [hF, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, localAddChar_apply]
    simp only [AddChar.compAddMonoidHom_apply]
    ring
  have h1 : ∫ x, I (x + y₀) ∂μ v = ∫ x, I x ∂μ v := integral_add_right_eq_self _ y₀
  rw [funext htrans, integral_const_mul] at h1
  have hne : localAddChar ψ v (-y₀) ≠ 1 := by
    intro h
    apply hψy₀
    rw [AddChar.map_neg_eq_inv, inv_eq_one] at h
    exact h
  have h3 : (localAddChar ψ v (-y₀) - 1) * ∫ x, I x ∂μ v = 0 := by
    rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
