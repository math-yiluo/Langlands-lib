import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerCharacterScaling
import Langlands.Covering.KazhdanPatterson.KPComplexSplittingFactors
import Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning

/-! # The mixed local arguments in the rank-two Whittaker expansion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.Covering.GenuineAutomorphic
open RestrictedProductCocycleData (restrictIn_apply_of_mem restrictIn_apply_of_notMem)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)

local notation "V" => kpArchimedeanPlaces K
local notation "R" => D.RestrictedLocalCovers
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- Use the components of `t⁻¹` at infinity and those of `y` at finite places. -/
def kpRankTwoWhittakerMixedLift (t y : R) : R :=
  D.restrictIn Vᶜ y * D.restrictIn V t⁻¹

omit [NeZero n] in
theorem kpRankTwoWhittakerMixedLift_inl (t y : R) (v : Langlands.Global.FinitePlace K) :
    kpRankTwoWhittakerMixedLift D t y (.inl v) = y (.inl v) := by
  change D.restrictIn Vᶜ y (.inl v) * D.restrictIn V t⁻¹ (.inl v) = _
  rw [restrictIn_apply_of_mem (S := Vᶜ) _ (inl_notMem_kpArchimedeanPlaces v),
    restrictIn_apply_of_notMem _ (inl_notMem_kpArchimedeanPlaces v), mul_one]

omit [NeZero n] in
theorem kpRankTwoWhittakerMixedLift_inr (t y : R) (v : NumberField.InfinitePlace K) :
    kpRankTwoWhittakerMixedLift D t y (.inr v) = (t (.inr v))⁻¹ := by
  change D.restrictIn Vᶜ y (.inr v) * D.restrictIn V t⁻¹ (.inr v) = _
  rw [restrictIn_apply_of_notMem _ (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v)),
    restrictIn_apply_of_mem _ (inr_mem_kpArchimedeanPlaces v), one_mul]
  rfl

/-- The compensating translate at infinity, independent of the finite argument. -/
def kpRankTwoWhittakerArchimedeanTranslate (t : R) : E := D.coverMap (D.restrictIn V t⁻¹)

omit [NeZero n] in
theorem coverMap_kpRankTwoWhittakerMixedLift_of_infinite_eq_one (t y : R)
    (hy : ∀ v : NumberField.InfinitePlace K, y (.inr v) = 1) :
    D.coverMap (kpRankTwoWhittakerMixedLift D t y) =
      D.coverMap y * kpRankTwoWhittakerArchimedeanTranslate D t := by
  have he : D.restrictIn Vᶜ y = y := by
    apply RestrictedProduct.ext
    rintro (v | v)
    · exact restrictIn_apply_of_mem (S := Vᶜ) y (inl_notMem_kpArchimedeanPlaces v)
    · exact (restrictIn_apply_of_notMem y
        (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v))).trans (hy v).symm
  rw [kpRankTwoWhittakerMixedLift, he, map_mul, kpRankTwoWhittakerArchimedeanTranslate]

omit [NeZero n] in
theorem kpRankTwoWhittakerArchimedeanTranslate_commute (t : R) (v : Langlands.Global.FinitePlace K)
    (x : (D.localCocycle (.inl v)).Extension) :
    Commute (kpRankTwoWhittakerArchimedeanTranslate D t) (D.localEmbedding (.inl v) x) := by
  let y := RestrictedProduct.mulSingle D.liftedLevel (.inl v) x
  have he : D.restrictIn Vᶜ y = y := by
    apply RestrictedProduct.ext
    rintro (q | q)
    · exact restrictIn_apply_of_mem (S := Vᶜ) y (inl_notMem_kpArchimedeanPlaces q)
    · rw [restrictIn_apply_of_notMem y (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces q))]
      exact (RestrictedProduct.mulSingle_eq_of_ne D.liftedLevel x (show Sum.inr q ≠ Sum.inl v by simp)).symm
  have h := D.commute_coverMap_restrictIn_restrictIn_compl V t⁻¹ y
  rw [he] at h
  exact h

/-- Multiplication by `t` cancels the infinite components of the mixed lift. -/
def kpRankTwoWhittakerFiniteArgument (t y : R) : kpFiniteAdelicCover D :=
  ⟨D.coverMap t * D.coverMap (kpRankTwoWhittakerMixedLift D t y), by
    apply mem_kpFiniteAdelicCover_of_eval
    intro v
    rw [← map_mul, kpAdelicGLEval_projection_coverMap]
    change (t (.inr v) * kpRankTwoWhittakerMixedLift D t y (.inr v)).right = _
    rw [kpRankTwoWhittakerMixedLift_inr, mul_inv_cancel]
    rfl⟩

variable [CompactSpace (AdeleQuotient K)] [TopologicalSpace D.cocycle.Extension]
  [ContinuousMul D.cocycle.Extension] {σ : RationalGL K 2 →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (hA : ∀ a : A, a ^ n = 1) (ψ : AddChar (Adeles K) Circle)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)

include hA hψK in
theorem borelWhittakerCoefficient_kpRankTwoWhittakerFiniteArgument
    (a : Kˣ) (t y : R) (ht : D.coverMap t = σ (diagonalMatrixUnits K ![a, 1]))
    {φ : E → ℂ} (hφ : ∀ γ e, φ (σ γ * e) = φ e) :
    borelWhittakerCoefficient U ψ φ (kpRankTwoWhittakerFiniteArgument D t y) =
      borelWhittakerCoefficient U
        (ψ.compAddMonoidHom (AddMonoidHom.mulLeft (algebraMap K (Adeles K) (a : K)))) φ
        (D.coverMap (kpRankTwoWhittakerMixedLift D t y)) := by
  have h := borelWhittakerCoefficient_rankTwo_scale U (kpNumberFieldAdelicProjection_ker_commute D)
    (NeZero.pos n) (kpNumberFieldAdelicProjection_ker_pow D hA) hφ ψ hψK a
    (D.coverMap (kpRankTwoWhittakerMixedLift D t y))
  rw [← ht] at h
  exact h.symm

include hA hψK in
theorem borelWhittakerCoefficient_kpRankTwoWhittakerFiniteArgument_of_infinite_eq_one
    (a : Kˣ) (t y : R) (ht : D.coverMap t = σ (diagonalMatrixUnits K ![a, 1]))
    (hy : ∀ v : NumberField.InfinitePlace K, y (.inr v) = 1)
    {φ : E → ℂ} (hφ : ∀ γ e, φ (σ γ * e) = φ e) :
    borelWhittakerCoefficient U ψ φ (kpRankTwoWhittakerFiniteArgument D t y) =
      borelWhittakerCoefficient U
        (ψ.compAddMonoidHom (AddMonoidHom.mulLeft (algebraMap K (Adeles K) (a : K))))
        (fun g => φ (g * kpRankTwoWhittakerArchimedeanTranslate D t)) (D.coverMap y) := by
  rw [borelWhittakerCoefficient_kpRankTwoWhittakerFiniteArgument D U hA ψ hψK a t y ht hφ,
    coverMap_kpRankTwoWhittakerMixedLift_of_infinite_eq_one D t y hy,
    borelWhittakerCoefficient_mul_right]

end Langlands.KazhdanPatterson
