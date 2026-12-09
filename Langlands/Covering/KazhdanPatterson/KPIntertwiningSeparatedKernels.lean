import Langlands.Covering.KazhdanPatterson.KPFiniteSliceExpansion
import Langlands.Covering.KazhdanPatterson.KPIntertwiningPlaceSplit
import Langlands.Covering.KazhdanPatterson.KPStarSectionExchange

/-! # Separated kernels for the adelic intertwining integral -/

noncomputable section

open Filter NumberField Set
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1) (w : Equiv.Perm (Fin r))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Roots" => permutationInversions r w⁻¹
local notation "S" => kpArchimedeanPlaces K

private theorem finite_projection_coverMap_restrictIn (z : D.RestrictedLocalCovers) :
    AdelicGL.finite K r (p (D.coverMap (D.restrictIn S z))) = 1 := by
  rw [projection_coverMap_restrictIn]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ((idempotentRestrict (kpPlaceSetIdempotent S) (kpPlaceSetIdempotent_mul_self S)
    (p (D.coverMap z))) i j).2 = (1 : Matrix (Fin r) (Fin r) (FiniteAdeles K)) i j
  rw [idempotentRestrict_apply]
  rw [kpPlaceSetIdempotent_archimedeanPlaces]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The purely archimedean component of the argument of the intertwining kernel. -/
def kpArchimedeanIntertwiningArgument (a b : D.RestrictedLocalCovers)
    (x : Roots → InfiniteAdeles K) : kpPureArchimedeanSubgroup D :=
  let z := a * kpIntertwiningUnipotentFamily D hA w (fun i => (x i, 0)) * b
  ⟨D.coverMap (D.restrictIn S z), finite_projection_coverMap_restrictIn D z⟩

/-- The purely finite component of the argument of the intertwining kernel. -/
def kpFiniteIntertwiningArgument (a b : D.RestrictedLocalCovers)
    (y : Roots → FiniteAdeles K) : E :=
  D.coverMap (D.restrictIn Sᶜ (a * kpIntertwiningUnipotentFamily D hA w (fun i => (0, y i)) * b))

theorem infinite_projection_kpFiniteIntertwiningArgument (a b : D.RestrictedLocalCovers)
    (y : Roots → FiniteAdeles K) :
    AdelicGL.infinite K r (p (kpFiniteIntertwiningArgument D hA w a b y)) = 1 := by
  rw [kpFiniteIntertwiningArgument, projection_coverMap_restrictIn_compl]
  apply infinite_idempotentRestrict_of_fst_eq_zero
  simp

private theorem archimedean_argument_eq_restrictIn (a b : D.RestrictedLocalCovers)
    (x : Roots → InfiniteAdeles K) (y : Roots → FiniteAdeles K) :
    (kpArchimedeanIntertwiningArgument D hA w a b x).val =
      D.coverMap (D.restrictIn S
        (a * kpIntertwiningUnipotentFamily D hA w (fun i => (x i, y i)) * b)) := by
  unfold kpArchimedeanIntertwiningArgument
  simp only [map_mul, restrictIn_kpIntertwiningUnipotentFamily,
    kpPlaceSetIdempotent_archimedeanPlaces]
  have h : ((1, 0) : Adeles K) • (fun i => (x i, 0)) =
      ((1, 0) : Adeles K) • (fun i => (x i, y i)) := by
    funext i
    change (1 * x i, 0 * (0 : FiniteAdeles K)) = (1 * x i, 0 * y i)
    rw [mul_zero, zero_mul]
  rw [h]

private theorem finite_argument_eq_restrictIn_compl (a b : D.RestrictedLocalCovers)
    (x : Roots → InfiniteAdeles K) (y : Roots → FiniteAdeles K) :
    kpFiniteIntertwiningArgument D hA w a b y =
      D.coverMap (D.restrictIn Sᶜ
        (a * kpIntertwiningUnipotentFamily D hA w (fun i => (x i, y i)) * b)) := by
  unfold kpFiniteIntertwiningArgument
  simp only [map_mul, restrictIn_compl_kpIntertwiningUnipotentFamily,
    kpPlaceSetIdempotent_archimedeanPlaces]
  have h : (1 - ((1, 0) : Adeles K)) • (fun i => (0, y i)) =
      (1 - ((1, 0) : Adeles K)) • (fun i => (x i, y i)) := by
    funext i
    change ((1 - 1) * (0 : InfiniteAdeles K), (1 - 0) * y i) =
      ((1 - 1) * x i, (1 - 0) * y i)
    rw [sub_self, zero_mul, zero_mul]
  rw [h]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

private local instance : TopologicalSpace E := D.adelicTopology

local notation "liftFamily" => kpNumberFieldUnipotentLiftFamily D hOpen hπ
local notation "H" => fun (ν : Fin r → ℂ) (e : E) => borelIwasawaHeightCharacter ν (p e)
local notation "B∞" => kpArchimedeanIntertwiningArgument D hA w
local notation "Bf" => kpFiniteIntertwiningArgument D hA w

private theorem intertwining_argument_eq_coverMap (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    (Y : Roots → Adeles K) :
    (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift (liftFamily σ hA hσ) (weylInversionMatrix w Y) * D.coverMap b =
        D.coverMap (a * kpIntertwiningUnipotentFamily D hA w Y * b) := by
  rw [← ha, borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ,
    kpIntertwiningUnipotentFamily, map_mul, map_mul]

/-- The height of the coordinate kernel splits into a product of the heights of
its archimedean and finite components. -/
theorem kpIntertwiningKernel_height_split (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    (ν : Fin r → ℂ) (x : Roots → InfiniteAdeles K) (y : Roots → FiniteAdeles K) :
    borelIntertwiningIntegrand (liftFamily σ hA hσ) w (H ν) (D.coverMap b) (fun i => (x i, y i)) =
      H ν (B∞ a b x).val * H ν (Bf a b y) := by
  rw [borelIntertwiningIntegrand, intertwining_argument_eq_coverMap D hA w hOpen hπ σ hσ a b ha,
    archimedean_argument_eq_restrictIn D hA w a b x y,
    finite_argument_eq_restrictIn_compl D hA w a b x y]
  have hS (v : NumberField.InfinitePlace K) : Sum.inr v ∈ S := ⟨v, rfl⟩
  exact borelIwasawaHeightCharacter_projection_coverMap_eq_mul D hS ν _

/-- A flat kernel is a finite sum of products when the section admits an
expansion in fixed archimedean profiles. -/
theorem kpIntertwiningKernel_flat_split (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) {m : ℕ} (f : E → ℂ) (t : Fin m → E)
    (q : E → Fin m → ℂ)
    (hf : ∀ e : E, AdelicGL.infinite K r (p e) = 1 → ∀ d : kpPureArchimedeanSubgroup D,
      f (d.val * e) = ∑ j, q e j * f (d.val * t j))
    (a b : D.RestrictedLocalCovers)
    (ha : D.coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    (ν : Fin r → ℂ) (x : Roots → InfiniteAdeles K) (y : Roots → FiniteAdeles K) :
    borelIntertwiningIntegrand (liftFamily σ hA hσ) w (flatBorelFamily p f ν) (D.coverMap b)
        (fun i => (x i, y i)) =
      ∑ j, (H ν (B∞ a b x).val * f ((B∞ a b x).val * t j)) *
        (H ν (Bf a b y) * q (Bf a b y) j) := by
  let Y : Roots → Adeles K := fun i => (x i, y i)
  let z := a * kpIntertwiningUnipotentFamily D hA w Y * b
  have harg : D.coverMap z = (B∞ a b x).val * Bf a b y := by
    rw [archimedean_argument_eq_restrictIn D hA w a b x y,
      finite_argument_eq_restrictIn_compl D hA w a b x y,
      ← D.coverMap_restrictIn_mul_restrictIn_compl S]
  rw [borelIntertwiningIntegrand, intertwining_argument_eq_coverMap D hA w hOpen hπ σ hσ a b ha,
    flatBorelFamily_eq_borelIwasawaHeightCharacter]
  change H ν (D.coverMap z) * f (D.coverMap z) = _
  have hH : H ν (D.coverMap z) = H ν (B∞ a b x).val * H ν (Bf a b y) := by
    simpa only [borelIntertwiningIntegrand,
      intertwining_argument_eq_coverMap D hA w hOpen hπ σ hσ a b ha] using
      kpIntertwiningKernel_height_split D hA w hOpen hπ σ hσ a b ha ν x y
  rw [hH, harg, hf _ (infinite_projection_kpFiniteIntertwiningArgument D hA w a b y),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

include hOpen hπ in
private theorem continuous_coverMap_kpIntertwiningUnipotentFamily (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) :
    Continuous (fun Y : Roots → Adeles K =>
      D.coverMap (kpIntertwiningUnipotentFamily D hA w Y)) := by
  let _ := D.adelic_isTopologicalGroup hOpen
  have heq (Y : Roots → Adeles K) :
      D.coverMap (kpIntertwiningUnipotentFamily D hA w Y) =
        borelUnipotentLift (liftFamily σ hA hσ) (weylInversionMatrix w Y) := by
    rw [borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ]
    rfl
  simp_rw [heq]
  exact continuous_borelUnipotentLift_weylInversionMatrix (liftFamily σ hA hσ) w

include hOpen hπ in
theorem continuous_kpArchimedeanIntertwiningArgument (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) (a b : D.RestrictedLocalCovers) :
    Continuous (fun x => (B∞ a b x).val) := by
  let _ := D.adelic_isTopologicalGroup hOpen
  let j (x : Roots → InfiniteAdeles K) (i : Roots) : Adeles K := (x i, 0)
  have hj : Continuous j :=
    continuous_pi fun i => (continuous_apply i).prodMk continuous_const
  have h : Continuous (fun (x : Roots → InfiniteAdeles K) (i : Roots) =>
      kpPlaceSetIdempotent S * j x i) :=
    continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp hj)
  simp only [kpArchimedeanIntertwiningArgument, map_mul, restrictIn_kpIntertwiningUnipotentFamily]
  exact (continuous_const.mul
    ((continuous_coverMap_kpIntertwiningUnipotentFamily D hA w hOpen hπ σ hσ).comp h)).mul
      continuous_const

include hOpen hπ in
theorem continuous_kpFiniteIntertwiningArgument (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) (a b : D.RestrictedLocalCovers) :
    Continuous (fun y => Bf a b y) := by
  let _ := D.adelic_isTopologicalGroup hOpen
  let j (y : Roots → FiniteAdeles K) (i : Roots) : Adeles K := (0, y i)
  have hj : Continuous j :=
    continuous_pi fun i => continuous_const.prodMk (continuous_apply i)
  have h : Continuous (fun (y : Roots → FiniteAdeles K) (i : Roots) =>
      (1 - kpPlaceSetIdempotent S) * j y i) :=
    continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp hj)
  simp only [kpFiniteIntertwiningArgument, map_mul, restrictIn_compl_kpIntertwiningUnipotentFamily]
  exact (continuous_const.mul
    ((continuous_coverMap_kpIntertwiningUnipotentFamily D hA w hOpen hπ σ hσ).comp h)).mul
      continuous_const

end Langlands.KazhdanPatterson
