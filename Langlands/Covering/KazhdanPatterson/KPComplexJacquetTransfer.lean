import Langlands.Covering.KazhdanPatterson.KPComplexEisensteinReplacement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationConstruction
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationReduction
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationSeminormBound

/-! # Transfer of identities for products of entire Jacquet values -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Archimedean Filter _root_.MeasureTheory Langlands.Global.RankinSelbergGlobal
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical _root_.Topology Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" => NumberField.InfinitePlace K
local notation "G" => GeneralLinear r ℂ
local notation "R" => Fin r → ℂ
local notation "Y" => Matrix.unitaryGroup (Fin r) ℂ
local notation "μ" => ComplexGodement.compactMatrixHaar r
local instance : MeasurableSpace Y := borel _
local instance : BorelSpace Y := ⟨rfl⟩

variable [IsTotallyComplex K] {j : KPComplexPlaceLiftFamily D}
set_option hygiene false in
local notation "Sec" => ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
  (projection (D.localCocycle (.inr v)) (j v g)) = g

/-- Genuine tensor sections with compact-finite factors are compact-finite. -/
theorem IsKPComplexSectionFactorization.isInfiniteCompactFinite (hj : Sec)
    {f : E → ℂ} {ε : A →* ℂˣ} (hf : IsGenuine (inl D.cocycle) ε f)
    {B : kpFiniteAdelicCover D → ℂ} {F : V → G → ℂ}
    (h : IsKPComplexSectionFactorization D j f B F)
    (hF : ∀ v, F v ∈ kFiniteVectors (Whittaker.rightTranslation ℂ G) (unitaryCompact ℂ r)) :
    IsInfiniteCompactFinite p f := by
  have he (g : E) : f g = B ⟨_, kpSplitFinitePart_mem hj g⟩ *
      ∏ v, F v (kpSplitComplexCoordinates D g v) := by
    have H := h ⟨_, kpSplitFinitePart_mem hj g⟩ (kpSplitComplexCoordinates D g)
    simpa only [kpSplitFinitePart_mul_lift] using H
  by_cases hn : ∃ y : V → G, (∏ v, F v (y v)) ≠ 0
  · obtain ⟨y, hy⟩ := hn
    have hh := kpReplaceComplexFactors_compactFinite hj hf y hF
    have eq : f = (∏ v, F v (y v))⁻¹ • kpReplaceComplexFactors j f y F := by
      funext g
      have H := h ⟨_, kpSplitFinitePart_mem hj g⟩ y
      rw [Pi.smul_apply, smul_eq_mul, kpReplaceComplexFactors, H, he g]
      field_simp
    rw [eq]
    exact hh.smul _
  · push Not at hn
    have hz : f = 0 := by
      funext g
      rw [he, hn (kpSplitComplexCoordinates D g), mul_zero]
      rfl
    rw [hz]
    exact isInfiniteCompactFinite_zero

/-- Average on the right at one complex place. -/
def kpUnitaryPlaceAverage (j : KPComplexPlaceLiftFamily D) (v : V) (w : C(Y, ℂ))
    (f : E → ℂ) (g : E) : ℂ :=
  ∫ b : Y, w b * f (g * D.localEmbedding (.inr v) (j v (Unitary.toUnits b))) ∂μ

omit [IsTotallyComplex K] in
/-- The averaged tensor has just its indicated factor replaced. -/
theorem IsKPComplexSectionFactorization.average
    {f : E → ℂ} {B : kpFiniteAdelicCover D → ℂ} {F : V → G → ℂ}
    (hf : IsKPComplexSectionFactorization D j f B F) (v : V) (w : C(Y, ℂ))
    (H : G → ℂ) (hH : ∀ x, H x = ∫ y, w y * F v (x * Unitary.toUnits y) ∂μ) :
    IsKPComplexSectionFactorization D j (kpUnitaryPlaceAverage j v w f) B
      (Function.update F v H) := by
  intro g x
  rw [kpUnitaryPlaceAverage, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    Function.update_self, hH, ← integral_mul_const, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  rw [← kpAdelicComplexLift_single (j := j), mul_assoc, ← map_mul, hf,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Pi.mul_apply, Pi.mulSingle_eq_same]
  have he : (∏ i ∈ Finset.univ.erase v, F i ((x * (Pi.mulSingle v (Unitary.toUnits b) : V → G)) i)) =
      ∏ i ∈ Finset.univ.erase v, Function.update F v H i (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hn := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hn, Pi.mul_apply, Pi.mulSingle_eq_of_ne hn, mul_one]
  rw [he]
  ring

/-- A scalar functional on a section space admits continuous test functions for
right averages at the complex places. -/
def KPUnitaryAverageEvaluation (j : KPComplexPlaceLiftFamily D) (S : Submodule ℂ (E → ℂ))
    (L : (E → ℂ) → ℂ) : Prop :=
  ∀ f ∈ S, ∀ v : V, ∃ u : C(Y, ℂ), u 1 = L f ∧
    ∀ w : C(Y, ℂ), kpUnitaryPlaceAverage j v w f ∈ S ∧
      L (kpUnitaryPlaceAverage j v w f) = ∫ b, w b * u b ∂μ

omit [NeZero n] [IsTotallyComplex K] in
/-- Scalar multiples admit the same integral description. -/
theorem KPUnitaryAverageEvaluation.const_mul {S : Submodule ℂ (E → ℂ)} {L : (E → ℂ) → ℂ}
    (h : KPUnitaryAverageEvaluation j S L) (a : ℂ) :
    KPUnitaryAverageEvaluation j S (fun f => a * L f) := by
  intro f hf v
  obtain ⟨u, hu, hw⟩ := h f hf v
  refine ⟨⟨fun b => a * u b, continuous_const.mul u.continuous⟩, congrArg (a * ·) hu, fun w =>
    ⟨(hw w).1, ?_⟩⟩
  dsimp only
  rw [(hw w).2, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun b => mul_left_comm _ _ _)

omit [IsTotallyComplex K] in
set_option maxHeartbeats 800000 in
/-- Transfer a scalar tensor identity at a fixed spectral parameter by replacing one
unitary factor at a time with its compact-finite averages. -/
theorem KPUnitaryAverageEvaluation.transfer {S : Submodule ℂ (E → ℂ)} {L : (E → ℂ) → ℂ}
    (h : KPUnitaryAverageEvaluation j S L) (hr : 0 < r)
    {k : V → Fin r → ℤ} (s z : V → R)
    {J : V → (R) → (G → ℂ) →ₗ[ℂ] ℂ}
    (hJ : ∀ v, IsKPComplexEntireJacquetContinuation (k v) (J v))
    (a : ℂ) (B : kpFiniteAdelicCover D → ℂ)
    (hfin : ∀ (F : V → (R) → G → ℂ) (f : E → ℂ),
      (∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) → f ∈ S →
      IsKPComplexSectionFactorization D j f B (fun v => F v (s v)) →
      L f = a * ∏ v, J v (z v) (F v (z v)))
    (F : V → (R) → G → ℂ) (f : E → ℂ) (hF : ∀ v, IsKPComplexFlatFamily (k v) (F v))
    (hf : f ∈ S) (hfac : IsKPComplexSectionFactorization D j f B (fun v => F v (s v))) :
    L f = a * ∏ v, J v (z v) (F v (z v)) := by
  have happrox (v : V) (H : (R) → G → ℂ) (hH : IsKPComplexFlatFamily (k v) H) :
      KPComplexJacquetApproximation (k v) H := by
    cases r with
    | zero => exact (lt_irrefl _ hr).elim
    | succ r =>
      exact kpComplexJacquetApproximation_succ kpComplexJacquetContinuationSeminormBound (k v) H hH
  suffices hh : ∀ P : Finset V, (∀ v ∉ P, IsKPComplexKFiniteFlatFamily (k v) (F v)) →
      L f = a * ∏ v, J v (z v) (F v (z v)) from hh Finset.univ (by simp)
  intro P
  induction P using Finset.induction_on generalizing F f with
  | empty => exact fun hh => hfin F f (fun v => hh v (by simp)) hf hfac
  | @insert v P hv ih =>
    intro hP
    obtain ⟨u, hu, hav⟩ := h f hf v
    obtain ⟨w, H, c, c₀, hw, hH, hHk, hHe, hcd, hce, hc, hc₀d, hc₀e⟩ := happrox v (F v) (hF v)
    have he (t : ℕ) : (∫ y, w t y * u y ∂μ) =
        a * ∏ i, J i (z i) (Function.update F v (H t) i (z i)) := by
      rw [← (hav (w t)).2]
      apply ih (Function.update F v (H t)) _ _ (hav (w t)).1
      · have heq : (fun i => Function.update F v (H t) i (s i)) =
            Function.update (fun i => F i (s i)) v (H t (s v)) := by
          funext i
          by_cases h : i = v <;> simp [h]
        rw [heq]
        exact hfac.average v (w t) _ (hHe t (s v))
      · intro i hi
        by_cases hi' : i = v
        · subst i
          rw [Function.update_self]
          exact ⟨hH t, hHk t⟩
        · rw [Function.update_of_ne hi']
          exact hP i (by simp [hi, hi'])
      · intro i
        by_cases hi' : i = v
        · subst i
          rw [Function.update_self]
          exact hH t
        · rw [Function.update_of_ne hi']
          exact hF i
    rw [← hu]
    refine tendsto_nhds_unique ((hw u).congr' (Eventually.of_forall he)) ?_
    refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_)
    by_cases hi : i = v
    · subst i
      have hc₀eq := eq_of_differentiable_of_eqOn_dominant hc₀d (hJ v _ (hF v)).1
        (fun b hb => (hc₀e b hb).trans ((hJ v _ (hF v)).2 b hb).symm)
      have ht := hc (z v)
      rw [hc₀eq] at ht
      refine ht.congr' (Eventually.of_forall fun t => ?_)
      simp only [Function.update_self]
      exact congrFun (eq_of_differentiable_of_eqOn_dominant (hcd t) (hJ v _ (hH t)).1
        (fun b hb => (hce t b hb).trans ((hJ v _ (hH t)).2 b hb).symm)) _
    · simp only [Function.update_of_ne hi]
      exact tendsto_const_nhds

end Langlands.KazhdanPatterson
