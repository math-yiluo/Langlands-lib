import Langlands.Covering.KazhdanPatterson.KPSelectedGridIntegral
import Langlands.Covering.KazhdanPatterson.KPSelectedSphericalContinuation

/-! # Continuation from archimedean and finite grid integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicCoordinateExhaustion Langlands.Global.HeckeEulerProduct
open Langlands.Global.RankinSelbergGlobal.RectangleTate Langlands.LocalFactor.Archimedean
open HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace

universe u v

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

set_option quotPrecheck false

local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => D.cocycle.Extension
local notation "E" q:max => (D.localCocycle q).Extension
local notation "W" => Equiv.Perm (Fin r)
local notation "P(" S ")" => kpSelectedCoverPlaces S
local notation "Z(" S ")" => (∀ q : S, E (Sum.inl q.val))
local notation "F" q:max => (HeightOneSpectrum.adicAbv K q).Completion
local notation "I(" w ")" => (permutationInversions r w)
local notation "R" => {v : NumberField.InfinitePlace K // v.IsReal}
local notation "C" => {v : NumberField.InfinitePlace K // v.IsComplex}
local notation "AdeleMeasure" => @Measure (Adeles K) (borel (Adeles K))

set_option quotPrecheck true

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance (q : FinitePlace K) : MeasurableSpace (F q) := borel _

/-- The product of the infinite reciprocal factors for the input inversions. -/
def kpSelectedArchimedeanDenominator (w : W) (dR : I(w) → R → RealCharacterData)
    (dC : I(w) → C → ComplexCharacterData) (ν : Fin r → ℂ) : ℂ :=
  ∏ p : I(w), (∏ q : R, (dR p q).lFactor.denominator ((n : ℂ) * (ν p.val.1 - ν p.val.2))) *
    ∏ q : C, (dC p q).lFactor.denominator ((n : ℂ) * (ν p.val.1 - ν p.val.2))

/-- The product of the finite reciprocal factors at one place for the input inversions. -/
def kpSelectedFiniteDenominator (w : W) (χ : Fin r → Fin r → HeckeCharacter K)
    (q : FinitePlace K) (ν : Fin r → ℂ) : ℂ :=
  ∏ p : I(w), (1 - coeff (χ p.val.1 p.val.2) q ((n : ℂ) * (ν p.val.1 - ν p.val.2)))

omit [NeZero n] in
theorem kpSphericalComplementDenominator_prod_eq (S : Finset (FinitePlace K))
    (w : W) (χ : Fin r → Fin r → HeckeCharacter K)
    (dR : I(w) → R → RealCharacterData) (dC : I(w) → C → ComplexCharacterData)
    (ν : Fin r → ℂ) :
    (∏ p : I(w), kpSphericalComplementDenominator (χ p.val.1 p.val.2) (dR p) (dC p) S
      ((n : ℂ) * (ν p.val.1 - ν p.val.2))) =
      kpSelectedArchimedeanDenominator (n := n) w dR dC ν *
        ∏ q : S, kpSelectedFiniteDenominator (n := n) w χ q.val ν := by
  simp only [kpSphericalComplementDenominator, kpSelectedArchimedeanDenominator,
    kpSelectedFiniteDenominator, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  exact (Finset.prod_attach S _).symm

variable [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]

private local instance : TopologicalSpace G := D.adelicTopology

variable (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (S : Finset (FinitePlace K))

set_option maxHeartbeats 850000 in
/-- Product continuation of the selected integral from normalized grid kernels.
The finite kernels are entire and the joint archimedean kernels continue in the
common strip. -/
def KPSelectedGridContinuationStatement : Prop :=
  have := ‹∀ q, IsTopologicalGroup (D.localCocycle q).Extension›
  ∀ (μA : AdeleMeasure), IsCovolumeOneAdeleHaar μA →
  ∀ (μ : ∀ q : S, Measure (FiniteCompletion K q.val)) [∀ q, (μ q).IsAddHaarMeasure],
    (∀ q, μ q (q.val.adicCompletionIntegers K) = 1) →
  ∀ (l : Fin r → ℝ) (χ : Fin r → Fin r → HeckeCharacter K) (w : W)
    (f : G → ℂ), Continuous f → ∀ (a x : D.RestrictedLocalCovers)
    (s : Finset Z(S)) (e : ∀ q : S, E (Sum.inl q.val) → E (Sum.inl q.val) → ℂ),
    let g := fun t ν => kpSelectedArchimedeanGridKernel D hA S f ν w a x t
    let k (t : Z(S)) (q : S) (ν : Fin r → ℂ) : (I(w⁻¹) → F q.val) → ℂ :=
      kpIntertwiningLocalFactor D hA ν w a x (.inl q.val) (e q (t q))
    let μArch := kpSelectedArchimedeanGridMeasure (K := K) w
    let μF := fun q : S => Measure.pi fun _ : I(w⁻¹) => kpSelectedFiniteLocalMeasure q.val (μ q)
    (∀ ν b, kpSelectedIntertwiningLocalIntegrand D hA S f ν w a x b =
      ∑ t ∈ s, g t ν b.1 * ∏ q : S, k t q ν
        (fun i => (finitePlaceCompletionRingEquiv q.val).symm (b.2 q i))) →
    (∀ t ∈ s, ∀ q : S, ∃ H : (Fin r → ℂ) → ℂ, Differentiable ℂ H ∧
      ∀ ν ∈ kpEisensteinConvergenceSet l, Integrable (k t q ν) (μF q) ∧
        H ν = kpSelectedFiniteDenominator (n := n) w χ q.val ν * ∫ b, k t q ν b ∂(μF q)) →
    (∀ (dR : I(w) → R → RealCharacterData) (dC : I(w) → C → ComplexCharacterData),
      (∀ p q, IsRealCharacterPresentation q.2
        ((χ p.val.1 p.val.2).infiniteComponent q.1) (dR p q)) →
      (∀ p q, IsComplexCharacterPresentation q.2
        ((χ p.val.1 p.val.2).infiniteComponent q.1) (dC p q)) →
      ∃ (B : ℝ), ∀ t ∈ s, ∃ H : (Fin r → ℂ) → ℂ,
        DifferentiableOn ℂ H {ν | ∀ i j : Fin r, i < j →
          (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1} ∧
        ∀ ν ∈ kpEisensteinConvergenceSet l,
          (∀ p : I(w), B < ((n : ℂ) * (ν p.val.1 - ν p.val.2)).re) →
          Integrable (g t ν) μArch ∧
            H ν = kpSelectedArchimedeanDenominator (n := n) w dR dC ν *
              ∫ b, g t ν b ∂μArch) →
    HasKPSelectedSphericalContinuation n l w χ S (fun ν =>
      ∫ y in integralOutside I(w⁻¹) S,
        kpIntertwiningSelectedFactor D hA P(S) f ν w a x y
        ∂(Measure.pi fun _ : I(w⁻¹) => μA))

include hOpen hπ σ hσ in
set_option maxHeartbeats 1800000 in
theorem kpSelectedGridContinuation :
    KPSelectedGridContinuationStatement D hA S := by
  intro μA hμA μ hμ hunit l χ w f hf a x s e g k μArch μF hGrid hFin hArch dR dC hdR hdC
  obtain ⟨B, hArch⟩ := hArch dR dC hdR hdC
  choose HA hHA hAE using fun t : s => hArch t.val t.property
  choose HF hHF hFE using fun (t : s) (q : S) => hFin t.val t.property q
  let c : ℝ := (kpSelectedPlaceCovolume K)⁻¹ ^ Fintype.card ↥(I(w⁻¹))
  refine ⟨B, fun ν => (c : ℂ) * ∑ t : s, HA t ν * ∏ q : S, HF t q ν, ?_, ?_⟩
  · apply (differentiableOn_const (c := (c : ℂ))).mul
    apply DifferentiableOn.fun_sum
    intro t _
    have hProd (Q : Finset S) : Differentiable ℂ (fun ν => ∏ q ∈ Q, HF t q ν) := by
      induction Q using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using differentiable_const (c := (1 : ℂ))
      | @insert q Q hq ih =>
        simp only [Finset.prod_insert hq]
        exact (hHF t q).mul ih
    exact (hHA t).mul (hProd Finset.univ).differentiableOn
  · intro ν hν hB
    have hArchInt : ∀ t ∈ s, Integrable (g t ν) μArch :=
      fun t ht => (hAE ⟨t, ht⟩ ν hν hB).1
    have hFinInt : ∀ t ∈ s, ∀ q : S, Integrable (k t q ν) (μF q) :=
      fun t ht q => (hFE ⟨t, ht⟩ q ν hν).1
    dsimp only
    rw [kpSetIntegralSelectedIntertwining D hA hOpen hπ σ hσ S μA hμA μ hunit f hf ν w a x,
      kpSelectedGridIntegral D hA S f ν w a x s e μ (hGrid ν) hArchInt hFinInt,
      kpSphericalComplementDenominator_prod_eq]
    rw [← Finset.sum_attach s, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [(hAE t ν hν hB).2, fun q => (hFE t q ν hν).2, Finset.prod_mul_distrib]
    ring

end Langlands.KazhdanPatterson
