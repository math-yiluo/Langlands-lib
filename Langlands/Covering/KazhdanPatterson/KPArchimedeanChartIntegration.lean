import Langlands.Covering.KazhdanPatterson.KPSimpleRootArchimedeanCharts
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteFactorization

/-! # Integration of the archimedean product chart -/

noncomputable section

open MeasureTheory NumberField Set
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K]

local notation "Places" => ArchimedeanPlaceIndex K
local notation "Scalars" => archimedeanPlaceScalar K
local notation "W" => ℝ × ℝ
/-- A common compact rectangle containing both kinds of angle coordinates. -/
def kpRankOneChartRectangle : Set W :=
  Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi

theorem isCompact_kpRankOneChartRectangle : IsCompact kpRankOneChartRectangle :=
  isCompact_Icc.prod isCompact_Icc

theorem kpRankOneChartCoordinate_mem_rectangle (v : Places) (x : Scalars v) :
    kpRankOneChartCoordinate v x ∈ kpRankOneChartRectangle := by
  cases v with
  | inl v =>
    have hx := cotangentAngle_mem_Ioo x
    exact ⟨⟨(neg_nonpos.mpr Real.pi_pos.le).trans hx.1.le, hx.2.le⟩,
      ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩
  | inr v =>
    change ℂ at x
    change (Real.arcsin (radialParameter ‖x‖), Complex.arg x) ∈ kpRankOneChartRectangle
    exact ⟨⟨by linarith [Real.pi_pos, Real.neg_pi_div_two_le_arcsin (radialParameter ‖x‖)],
        by linarith [Real.pi_pos, Real.arcsin_le_pi_div_two (radialParameter ‖x‖)]⟩,
      ⟨(Complex.neg_pi_lt_arg x).le, Complex.arg_le_pi x⟩⟩

theorem measurable_kpRankOneChartCoordinate (v : Places) : Measurable (kpRankOneChartCoordinate v) := by
  cases v
  · exact continuous_cotangentAngle.measurable.prodMk measurable_const
  · exact measurable_polarMellinAngleCoordinates

variable [NumberField K]

local notation "μplaces" => Measure.pi (fun v : Places => (volume : Measure (Scalars v)))

/-- Integrate a compact amplitude against the product of the rank-one weights in
real and complex Lebesgue coordinates. -/
def kpRankOneChartIntegral (u : Places → ℂ) (F : (Places → W) → ℂ) : ℂ :=
  ∫ t : (∀ v : Places, Scalars v), (∏ v, kpRankOneChartWeight v (u v) (t v)) *
    F (fun v => kpRankOneChartCoordinate v (t v))
    ∂μplaces

theorem integrable_kpRankOneChartIntegral (u : Places → ℂ) (hu : ∀ v, 0 < (u v).re)
    {F : (Places → W) → ℂ} (hF : Continuous F) :
    Integrable (fun t : (∀ v : Places, Scalars v) => (∏ v, kpRankOneChartWeight v (u v) (t v)) *
      F (fun v => kpRankOneChartCoordinate v (t v))) μplaces := by
  have hw (v : Places) : Integrable (kpRankOneChartWeight v (u v)) volume := by
    cases v with
    | inl v => exact integrable_cotangentMellinWeight (hu (.inl v))
    | inr v => exact integrable_polarMellinWeight (hu (.inr v))
  have hp : Measurable (fun t : (∀ v : Places, Scalars v) => fun v => kpRankOneChartCoordinate v (t v)) :=
    Measurable.of_eval (fun v => (measurable_kpRankOneChartCoordinate v).comp (measurable_pi_apply v))
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_univ_pi fun _ : Places => isCompact_kpRankOneChartRectangle) hF.continuousOn
  exact (Integrable.fintype_prod_dep hw).smul_bdd B
    (hF.comp_stronglyMeasurable hp.stronglyMeasurable).aestronglyMeasurable
    (ae_of_all _ fun t => hB _ (fun v _ => kpRankOneChartCoordinate_mem_rectangle v (t v)))

omit [NumberField K] in
theorem differentiable_kpRankOneChartParameter {r : ℕ} (e : Fin 2 ↪ Fin r)
    (v : Places) (β : ℂ) : Differentiable ℂ (kpRankOneChartParameter e v β) := by
  cases v with
  | inl v =>
    change Differentiable ℂ (fun ν : Fin r → ℂ => kpRealRankOneParameter v e β ν)
    unfold kpRealRankOneParameter kpPlaceCorootExponent
    fun_prop
  | inr v =>
    change Differentiable ℂ (fun ν : Fin r → ℂ => kpComplexRankOneParameter v e β ν)
    unfold kpComplexRankOneParameter kpPlaceCorootExponent
    fun_prop

omit [NumberField K] in
theorem kpRankOneChartParameter_re {r : ℕ} (e : Fin 2 ↪ Fin r) (v : Places)
    (β : ℂ) (ν : Fin r → ℂ) :
    (kpRankOneChartParameter e v β ν).re =
      (ν (e 0)).re - (ν (e 1)).re + (kpRankOneChartParameter e v β 0).re := by
  cases v with
  | inl v =>
    simp [kpRankOneChartParameter, kpRealRankOneParameter, kpPlaceCorootExponent,
      show (ArchimedeanPlaceModel.ofIsReal v.property).place.mult = 1 from v.property.mult_eq_one]
    ring
  | inr v =>
    simp [kpRankOneChartParameter, kpComplexRankOneParameter, kpPlaceCorootExponent,
      show (ArchimedeanPlaceModel.ofIsComplex v.property).place.mult = 2 from v.property.mult_eq_two]
    ring

variable {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "coords" => archimedeanGLCoordinates K r
local notation "pr∞" => AdelicGL.infinite K r

omit [NeZero n] in
theorem continuous_kpArchimedeanChartProduct [TopologicalSpace E] [ContinuousMul E]
    (B : Places → W → E)
    (hB : ∀ v, Continuous (B v)) : Continuous (kpArchimedeanChartProduct D B) := by
  unfold kpArchimedeanChartProduct
  exact continuous_list_prod _ fun v _ => (hB v).comp (continuous_apply v)

theorem finite_projection_kpArchimedeanChartProduct (B : Places → W → E)
    (hB : ∀ v y, AdelicGL.finite K r (p (B v y)) = 1) (y : Places → W) :
    AdelicGL.finite K r (p (kpArchimedeanChartProduct D B y)) = 1 := by
  simp only [kpArchimedeanChartProduct, map_list_prod, List.map_map, Function.comp_def, hB]
  exact List.prod_eq_one (by simp)

theorem contMDiff_kpArchimedeanChartProduct (B : Places → W → E)
    (hB : ∀ v, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
      (fun y => coords (pr∞ (p (B v y))))) :
    ContMDiff 𝓘(ℝ, Places → W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
      (fun y => coords (pr∞ (p (kpArchimedeanChartProduct D B y)))) := by
  have h (l : List Places) :
      ContMDiff 𝓘(ℝ, Places → W) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
        (fun y : Places → W => coords (pr∞ (p ((l.map (fun v => B v (y v))).prod)))) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one]
      exact contMDiff_const
    | cons v l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      exact ((hB v).comp (contDiff_apply ℝ (fun _ : Places => W) v).contMDiff).mul ih
  exact h Finset.univ.toList.reverse

private local instance : MeasurableSpace (InfiniteAdeles K) := borel _
private local instance : BorelSpace (InfiniteAdeles K) := ⟨rfl⟩

variable {k k' : Fin r} (hk : k.val + 1 = k'.val) (hA : ∀ a : A, a ^ n = 1)

local notation "s" => simpleReflection k k'
local notation "Roots" => permutationInversions r s⁻¹
local notation "S" => kpArchimedeanPlaces K

private theorem borelIwasawaHeightCharacter_mul_of_archimedean_finite
    (ν : Fin r → ℂ) {a b : AdelicGL K r} (ha : AdelicGL.finite K r a = 1)
    (hb : AdelicGL.infinite K r b = 1) :
    borelIwasawaHeightCharacter ν (a * b) =
      borelIwasawaHeightCharacter ν a * borelIwasawaHeightCharacter ν b := by
  let e := kpPlaceSetIdempotent S
  have he := kpPlaceSetIdempotent_mul_self S
  have h₁ : idempotentRestrict e he (a * b) = a := by
    apply AdelicGL.ext_infinite_finite
    · rw [infinite_idempotentRestrict_of_fst_eq_one e he (by simp [e]), map_mul, hb, mul_one]
    · rw [ha, ← (AdelicGL.finite K r).map_one]
      apply Units.ext
      apply Matrix.ext
      intro i j
      simp only [AdelicGL.finite_apply, idempotentRestrict_apply]
      by_cases hij : i = j <;> simp [e, Matrix.one_apply, hij]
  have h₂ : idempotentRestrict (1 - e) (one_sub_idempotent he) (a * b) = b := by
    apply mul_left_cancel (a := a)
    exact (congrArg (· * _) h₁.symm).trans (idempotentRestrict_mul_compl e he (a * b))
  have hS (v : NumberField.InfinitePlace K) : Sum.inr v ∈ S := ⟨v, rfl⟩
  rw [borelIwasawaHeightCharacter_eq_mul_kpPlaceSetIdempotent hS ν (a * b), h₁, h₂]

include hk in
/-- Under the chart kernel identity, the archimedean profile integral for a
simple reflection is exactly the product Lebesgue integral of its compact amplitude.
The height factor at the fixed right translate is retained. -/
theorem kpArchimedeanProfileIntegral_simpleRoot_eq
    (B : Places → W → E) (a b : D.RestrictedLocalCovers) (φ : E → ℂ) (g : E) (ν : Fin r → ℂ)
    (u : Places → ℂ)
    (hkernel : ∀ t : (∀ v : Places, Scalars v),
      flatBorelFamily p φ ν
        ((kpArchimedeanIntertwiningArgument D hA s a b
          (fun _ => (infiniteAdelePlaceCoordinates K).symm t)).val * g) =
        (∏ v, kpRankOneChartWeight v (u v) (t v)) *
          flatBorelFamily p φ ν (kpArchimedeanChartProduct D B
            (fun v => kpRankOneChartCoordinate v (t v)) * (D.coverMap (D.restrictIn S b) * g)))
    (hfinite : AdelicGL.infinite K r (p g) = 1) :
    borelIwasawaHeightCharacter ν (p g) *
        kpArchimedeanProfileIntegral D hA s (infiniteAdeleLebesgue K) a b φ g ν =
      kpRankOneChartIntegral u (fun y => flatBorelFamily p φ ν
        (kpArchimedeanChartProduct D B y * (D.coverMap (D.restrictIn S b) * g))) := by
  let μroots := Measure.pi (fun _ : Roots => infiniteAdeleLebesgue K)
  let F : (Roots → InfiniteAdeles K) → ℂ := fun y =>
    borelIwasawaHeightCharacter ν (p g) *
      (borelIwasawaHeightCharacter ν (p (kpArchimedeanIntertwiningArgument D hA s a b y).val) *
        φ ((kpArchimedeanIntertwiningArgument D hA s a b y).val * g))
  let : Unique Roots := ⟨⟨simpleReflectionInversionIndex hk⟩, eq_simpleReflectionInversionIndex hk⟩
  let e := (MeasurableEquiv.funUnique Roots (InfiniteAdeles K)).trans
    (infiniteAdelePlaceCoordinates K)
  have he := measurePreserving_infiniteAdelePlaceCoordinates_funUnique K Roots
  have hμ : @Measure.pi Roots (fun _ => InfiniteAdeles K) Unique.fintype _
      (fun _ => infiniteAdeleLebesgue K) = μroots := by
    unfold μroots
    congr 1
    exact Subsingleton.elim _ _
  have he' : MeasurePreserving e μroots μplaces := by
    rw [← hμ]
    exact he
  rw [kpArchimedeanProfileIntegral, ← integral_const_mul, show _ = ∫ y, F y ∂μroots from rfl,
    ← he'.symm.integral_comp' F]
  unfold kpRankOneChartIntegral
  apply integral_congr_ae
  filter_upwards with t
  have hx : e.symm t = fun _ => (infiniteAdelePlaceCoordinates K).symm t := rfl
  change F (e.symm t) = _
  rw [hx, ← hkernel,
    flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul]
  unfold F
  let aArch := (kpArchimedeanIntertwiningArgument D hA s a b
    (fun _ => (infiniteAdelePlaceCoordinates K).symm t)).val
  have haArch : AdelicGL.finite K r (p aArch) = 1 :=
    (kpArchimedeanIntertwiningArgument D hA s a b _).property
  have hh : borelIwasawaHeightCharacter ν (p aArch * p g) =
      borelIwasawaHeightCharacter ν (p aArch) * borelIwasawaHeightCharacter ν (p g) :=
    borelIwasawaHeightCharacter_mul_of_archimedean_finite ν haArch hfinite
  rw [hh]
  ring

end Langlands.KazhdanPatterson
