import Langlands.Covering.KazhdanPatterson.KPArchimedeanJointConvergence
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceProduct

/-! # Convergence of partial archimedean inversion integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open IwasawaWeightPlaceFactorization PrimitiveAdelicHeight
open CuspidalPairEisenstein.ArchimedeanJacquet
open Langlands.NormalizedIntertwining.Archimedean.SphericalWeight
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "F" => archimedeanPlaceScalar K
local notation "P" q:max => (kpArchimedeanPlaceModel q)

/-- Inversion coordinates over a selected subset of the infinite places. -/
abbrev KPPartialArchimedeanInversionCoordinates (s : Finset I) (w : I → W) :=
  ∀ q : s, InversionRoot (w q.val) → F q.val

/-- The product measure on the inversion coordinates of the selected places. -/
abbrev kpPartialArchimedeanInversionMeasure (s : Finset I) (w : I → W) :
    Measure (KPPartialArchimedeanInversionCoordinates s w) :=
  Measure.pi fun q : s => Measure.pi fun _ : InversionRoot (w q.val) => kpArchimedeanScalarMeasure q.val

instance kpPartialArchimedeanInversionMeasure_sigmaFinite (s : Finset I) (w : I → W) :
    SigmaFinite (kpPartialArchimedeanInversionMeasure s w) := by
  let (q : s) : SigmaFinite (Measure.pi fun _ : InversionRoot (w q.val) =>
    kpArchimedeanScalarMeasure q.val) := Measure.pi.sigmaFinite _
  exact Measure.pi.sigmaFinite _

private theorem iwasawaWeight_eq_archimedean_prod (e : Fin r → ℝ) {g : AdelicGL K r}
    (hg : AdelicGL.finite K r g = 1) :
    iwasawaWeight K r e g =
      ∏ q : I, sphericalWeight (fun i => (Module.finrank ℝ (F q) : ℝ) * e i) ((P q).component g) := by
  rw [iwasawaWeight_eq_prod ∅ e (isIntegralOutside_of_finite_eq_one hg),
    Fintype.prod_sum_type]
  have hEmpty : (Finset.univ : Finset (↥(∅ : Finset (FinitePlace K)))) = ∅ :=
    Finset.univ_eq_empty_iff.mpr inferInstance
  simp only [hEmpty, Finset.prod_empty, mul_one]
  congr 1
  · refine Finset.prod_congr rfl fun q _ => ?_
    simp only [archimedeanPlaceScalar, Module.finrank_self, Nat.cast_one, one_mul]
    rfl
  · refine Finset.prod_congr rfl fun q _ => ?_
    simp only [archimedeanPlaceScalar, Complex.finrank_real_complex, Nat.cast_ofNat]
    rfl

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "Q" q:max => (P q).coveredFactorProjection p

set_option quotPrecheck true

/-- The product of lifted local inverse Weyl arguments at the places in `s`. -/
def kpPartialArchimedeanInversionArgument (s : Finset I) (w : I → W)
    (b : ∀ q : I, V q) (x : KPPartialArchimedeanInversionCoordinates s w) : E :=
  kpArchimedeanCoverProduct D s (fun q =>
    if hq : q ∈ s then kpArchimedeanLocalInversionArgument D hA q (w q) (b q) (x ⟨q, hq⟩) else 1)

theorem finite_projection_kpPartialArchimedeanInversionArgument (s : Finset I) (w : I → W)
    (b : ∀ q : I, V q) (x : KPPartialArchimedeanInversionCoordinates s w) :
    AdelicGL.finite K r (p (kpPartialArchimedeanInversionArgument D hA s w b x)) = 1 :=
  finite_projection_kpArchimedeanCoverProduct D s _

theorem component_kpPartialArchimedeanInversionArgument (s : Finset I) (w : I → W)
    (b : ∀ q : I, V q) (x : KPPartialArchimedeanInversionCoordinates s w) (q : I) :
    (P q).component (p (kpPartialArchimedeanInversionArgument D hA s w b x)) =
      if hq : q ∈ s then (Q q) (b q) * ((inversionCoordinates (w q)).symm (x ⟨q, hq⟩)).val else 1 := by
  rw [kpPartialArchimedeanInversionArgument, component_kpArchimedeanCoverProduct]
  by_cases hq : q ∈ s
  · rw [ite_eq_left hq, dite_eq_left hq, dite_eq_left hq,
      projection_kpArchimedeanLocalInversionArgument]
  · rw [ite_eq_right hq, dite_eq_right hq]

/-- Integrate the lifted partial inversion arguments against the local
additive measures at the selected infinite places. -/
def kpPartialArchimedeanInversionIntegral (s : Finset I) (w : I → W)
    (b : ∀ q : I, V q) (f : E → ℂ) (g : E) : ℂ :=
  ∫ x, f (kpPartialArchimedeanInversionArgument D hA s w b x * g)
    ∂(kpPartialArchimedeanInversionMeasure s w)

/-- The spherical weight of a lifted partial inversion argument is
integrable for any fixed purely archimedean right multiplier. -/
def KPPartialArchimedeanWeightIntegrableStatement : Prop :=
  ∀ (l : Fin r → ℝ), (∀ i j : Fin r, i < j → l j < l i) →
  ∀ (s : Finset I) (w : I → W) (b : ∀ q : I, V q),
    (∀ q ∈ s, (Q q) (b q) = (permutation r (F q) (w q))⁻¹) →
    ∀ g : E, AdelicGL.finite K r (p g) = 1 →
      Integrable (fun x => iwasawaWeight K r (fun i => l i + borelRho r i)
        (p (kpPartialArchimedeanInversionArgument D hA s w b x * g)))
        (kpPartialArchimedeanInversionMeasure s w)

theorem kpPartialArchimedeanWeightIntegrable : KPPartialArchimedeanWeightIntegrableStatement D hA := by
  intro l hl s w b hb g hg
  let a := kpPartialArchimedeanInversionArgument D hA s w b
  let μ := kpPartialArchimedeanInversionMeasure s w
  let e (q : I) (i : Fin r) := (Module.finrank ℝ (F q) : ℝ) * (l i + borelRho r i)
  let y (q : I) := (P q).component (p g)
  let φ (q : s) (x : InversionRoot (w q.val) → F q.val) :=
    sphericalWeight (e q.val) ((permutation r (F q.val) (w q.val))⁻¹ *
      ((inversionCoordinates (w q.val)).symm x).val * y q.val)
  let C := ∏ q : {q : I // q ∉ s}, sphericalWeight (e q.val) (y q.val)
  have hφ (q : s) : Integrable (φ q) (Measure.pi fun _ : InversionRoot (w q.val) =>
      kpArchimedeanScalarMeasure q.val) :=
    integrable_sphericalWeight_inversionCoordinates (kpArchimedeanScalarMeasure q.val)
      (w q.val) l hl (y q.val)
  let (q : s) : SigmaFinite (Measure.pi fun _ : InversionRoot (w q.val) =>
    kpArchimedeanScalarMeasure q.val) := Measure.pi.sigmaFinite _
  have hprod : Integrable (fun x => (∏ q : s, φ q (x q)) * C) μ :=
    (Integrable.fintype_prod_dep hφ).mul_const C
  refine hprod.congr (ae_of_all _ fun x => ?_)
  have hfin : AdelicGL.finite K r (p (a x * g)) = 1 := by
    rw [map_mul, map_mul, hg, mul_one]
    exact finite_projection_kpPartialArchimedeanInversionArgument D hA s w b x
  change (∏ q : s, φ q (x q)) * C =
    iwasawaWeight K r (fun i => l i + borelRho r i) (p (a x * g))
  rw [iwasawaWeight_eq_archimedean_prod _ hfin,
    ← Fintype.prod_subtype_mul_prod_subtype (fun q : I => q ∈ s)]
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr ?_ fun q _ => ?_
    · ext q
      simp
    simp only [a, e, φ, y, map_mul, component_kpPartialArchimedeanInversionArgument,
      dite_eq_left q.property, hb q.val q.property]
  · refine Finset.prod_congr rfl fun q _ => ?_
    simp only [a, e, y, map_mul, component_kpPartialArchimedeanInversionArgument,
      dite_eq_right q.property, one_mul]

variable [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]

theorem continuous_kpPartialArchimedeanInversionArgument (hp : IsLocalHomeomorph p)
    (s : Finset I) (w : I → W) (b : ∀ q : I, V q) :
    Continuous (kpPartialArchimedeanInversionArgument D hA s w b) := by
  apply continuous_kpArchimedeanCoverProduct
  intro q
  by_cases hq : q ∈ s
  · simp only [dite_eq_left hq]
    exact (continuous_kpArchimedeanLocalInversionArgument D hA hp q (w q) (b q)).comp
      (continuous_apply (⟨q, hq⟩ : s))
  · simp only [dite_eq_right hq]
    exact continuous_const

/-- Continuity and a spherical bound give absolute convergence of the
partial inversion integral in the strictly dominant chamber. -/
theorem integrable_kpPartialArchimedeanInversionIntegrand (hp : IsLocalHomeomorph p)
    (l : Fin r → ℝ) (hl : ∀ i j : Fin r, i < j → l j < l i)
    {f : E → ℂ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ e : E, AdelicGL.finite K r (p e) = 1 →
      ‖f e‖ ≤ C * iwasawaWeight K r (fun i => l i + borelRho r i) (p e))
    (s : Finset I) (w : I → W) (b : ∀ q : I, V q)
    (hb : ∀ q ∈ s, (Q q) (b q) = (permutation r (F q) (w q))⁻¹)
    (g : E) (hg : AdelicGL.finite K r (p g) = 1) :
    Integrable (fun x => f (kpPartialArchimedeanInversionArgument D hA s w b x * g))
      (kpPartialArchimedeanInversionMeasure s w) := by
  have ha := continuous_kpPartialArchimedeanInversionArgument D hA hp s w b
  have hW := kpPartialArchimedeanWeightIntegrable D hA l hl s w b hb g hg
  refine (hW.const_mul C).mono' (hf.comp (ha.mul continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun x => hC _ ?_)
  rw [map_mul, map_mul, hg, mul_one]
  exact finite_projection_kpPartialArchimedeanInversionArgument D hA s w b x

end Langlands.KazhdanPatterson
