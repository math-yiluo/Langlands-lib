import Langlands.Covering.KazhdanPatterson.KPUnipotentLocalFamily
import Langlands.Global.AdeleHaarProduct

/-! # Finite and archimedean arguments of the adelic intertwining integral -/

noncomputable section

open Filter MeasureTheory NumberField Set
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open scoped Classical NNReal

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

set_option autoImplicit false

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K]

local notation "Places" => KTheory.NumberFieldPlace K

/-- The set of archimedean places in the place indexing of the adelic cover. -/
def kpArchimedeanPlaces (K : Type*) [Field K] [NumberField K] :
    Set (KTheory.NumberFieldPlace K) :=
  Set.range Sum.inr

@[simp] theorem kpPlaceSetIdempotent_archimedeanPlaces :
    kpPlaceSetIdempotent (kpArchimedeanPlaces K) = ((1, 0) : Adeles K) := by
  apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
  apply RestrictedProduct.ext
  rintro (v | w)
  · have h : (Sum.inl v : Places) ∉ kpArchimedeanPlaces K := by simp [kpArchimedeanPlaces]
    rw [show (kpNumberFieldAdeleEquiv (K := K)).symm
        (kpPlaceSetIdempotent (kpArchimedeanPlaces K)) (Sum.inl v) =
        kpAdeleEval (Sum.inl v) (kpPlaceSetIdempotent (kpArchimedeanPlaces K)) from rfl,
      kpAdeleEval_kpPlaceSetIdempotent_of_notMem h]
    change 0 = (finitePlaceCompletionRingEquiv v).symm 0
    rw [map_zero]
  · exact kpAdeleEval_kpPlaceSetIdempotent_of_mem (show (Sum.inr w : Places) ∈
        kpArchimedeanPlaces K from ⟨w, rfl⟩)

variable {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1) (w : Equiv.Perm (Fin r))

local notation "Roots" => permutationInversions r w⁻¹
local notation "E" => D.cocycle.Extension
local notation "S" => kpArchimedeanPlaces K

/-- The family of canonical unipotent lifts at the places, for the inversion
coordinates of a Weyl permutation. -/
def kpIntertwiningUnipotentFamily (Y : Roots → Adeles K) : D.RestrictedLocalCovers :=
  kpUnipotentLocalFamily D hA (borelMatrixUpperUnipotent (weylInversionMatrix w Y))

/-- Restriction of the unipotent family to a set of places restricts its
coordinates by the associated idempotent adele. -/
theorem restrictIn_kpIntertwiningUnipotentFamily (T : Set Places) (Y : Roots → Adeles K) :
    D.restrictIn T (kpIntertwiningUnipotentFamily D hA w Y) =
      kpIntertwiningUnipotentFamily D hA w (kpPlaceSetIdempotent T • Y) := by
  rw [kpIntertwiningUnipotentFamily, restrictIn_kpUnipotentLocalFamily, ← weylInversionMatrix_smul]
  rfl

/-- Restriction to the complementary set of places uses the complementary idempotent. -/
theorem restrictIn_compl_kpIntertwiningUnipotentFamily (T : Set Places) (Y : Roots → Adeles K) :
    D.restrictIn Tᶜ (kpIntertwiningUnipotentFamily D hA w Y) =
      kpIntertwiningUnipotentFamily D hA w ((1 - kpPlaceSetIdempotent T) • Y) := by
  rw [kpIntertwiningUnipotentFamily, restrictIn_compl_kpUnipotentLocalFamily,
    ← weylInversionMatrix_smul]
  rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
local instance : MeasurableSpace (InfiniteAdeles K) := borel _
local instance : MeasurableSpace (FiniteAdeles K) := borel _

/-- Pointwise separation of the two arguments of an intertwining kernel.
The family `a` represents the inverse Weyl lift and `b` represents the
right argument. Each factor only uses the indicated set of places. -/
theorem kpBorelIntertwiningIntegrand_eq_archimedean_finite
    (σ : RationalGL K r →* E)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (f : E → ℂ)
    (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    (x : Roots → InfiniteAdeles K) (y : Roots → FiniteAdeles K) :
    borelIntertwiningIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
        w f (D.coverMap b) (fun i => (x i, y i)) =
      f (D.coverMap
          (D.restrictIn S a * kpIntertwiningUnipotentFamily D hA w (fun i => (x i, 0)) *
            D.restrictIn S b) *
        D.coverMap
          (D.restrictIn Sᶜ a * kpIntertwiningUnipotentFamily D hA w (fun i => (0, y i)) *
            D.restrictIn Sᶜ b)) := by
  let Y : Roots → Adeles K := fun i => (x i, y i)
  have hArch : kpPlaceSetIdempotent S • Y = fun i => (x i, 0) := by
    rw [kpPlaceSetIdempotent_archimedeanPlaces]
    funext i
    change ((1 * x i, 0 * y i) : Adeles K) = (x i, 0)
    rw [one_mul, zero_mul]
  have hFin : (1 - kpPlaceSetIdempotent S) • Y = fun i => (0, y i) := by
    rw [kpPlaceSetIdempotent_archimedeanPlaces]
    funext i
    change (((1 - 1) * x i, (1 - 0) * y i) : Adeles K) = (0, y i)
    rw [sub_self, sub_zero, zero_mul, one_mul]
  change borelIntertwiningIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    w f (D.coverMap b) Y = _
  rw [borelIntertwiningIntegrand,
    borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ, ← ha]
  change f (D.coverMap a * D.coverMap (kpIntertwiningUnipotentFamily D hA w Y) * D.coverMap b) = _
  rw [← map_mul, ← map_mul, ← D.coverMap_restrictIn_mul_restrictIn_compl S]
  simp only [map_mul]
  rw [restrictIn_kpIntertwiningUnipotentFamily D hA w S,
    restrictIn_compl_kpIntertwiningUnipotentFamily D hA w S, hArch, hFin]

/-- The actual adelic intertwining integral as a finite-adelic integral of an
archimedean integral. The Haar ratio for one coordinate occurs once per
inversion of the Weyl permutation. -/
theorem kpBorelIntertwiningIntegral_eq_archimedean_finite
    (σ : RationalGL K r →* E)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (μ : Measure (Adeles K)) (μArch : Measure (InfiniteAdeles K)) (μFin : Measure (FiniteAdeles K))
    [SigmaFinite μArch] [SigmaFinite μFin]
    {c : ℝ≥0} (hc : 0 < c) (hμ : μ.map (adeleCoordinateSplit K) = c • μArch.prod μFin)
    (f : E → ℂ) (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    (hf : Integrable (borelIntertwiningIntegrand
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) w f (D.coverMap b))
      (Measure.pi fun _ : Roots => μ)) :
    borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
      μ w f (D.coverMap b) = (c ^ Fintype.card Roots : ℝ≥0) •
      ∫ y, (∫ x, f (D.coverMap
          (D.restrictIn S a * kpIntertwiningUnipotentFamily D hA w (fun i => (x i, 0)) *
            D.restrictIn S b) *
        D.coverMap
          (D.restrictIn Sᶜ a * kpIntertwiningUnipotentFamily D hA w (fun i => (0, y i)) *
            D.restrictIn Sᶜ b)) ∂(Measure.pi fun _ : Roots => μArch))
        ∂(Measure.pi fun _ : Roots => μFin) := by
  rw [borelIntertwiningIntegral,
    integral_adeleCoordinatesSplit μ μArch μFin hμ hc _ hf]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  have hxy : (adeleCoordinatesSplit K Roots).symm (x, y) = fun i => (x i, y i) :=
    funext (adeleCoordinatesSplit_symm_apply x y)
  rw [hxy]
  exact kpBorelIntertwiningIntegrand_eq_archimedean_finite D hA w hOpen hπ σ hσ f a b ha x y

end Langlands.KazhdanPatterson
