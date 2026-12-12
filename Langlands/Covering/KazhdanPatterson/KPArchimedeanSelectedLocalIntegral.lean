import Langlands.Covering.KazhdanPatterson.KPAdjacentSelectedTensorIntegral
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceProduct
import Langlands.Covering.KazhdanPatterson.KPCoveredLocalIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPRankOneCell

/-! # The selected integral in archimedean coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global hiding InfinitePlace
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open NormalizedTwoCocycle.Extension (projection)
open KTheory (placeCompletion)
open _root_.MeasureTheory
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

open private borelMatrixUpperUnipotent_simpleReflection from
  Langlands.Covering.KazhdanPatterson.KPSimpleRootMajorant

universe u v

variable {K : Type u} [Field K] [NumberField K]

local notation "I" => ArchimedeanPlaceIndex K
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "F" q:max => archimedeanPlaceScalar K q

/-- Every infinite place belongs to the selected set of cover places. -/
def kpSelectedInfiniteCoverPlace (S : Finset (FinitePlace K)) (w : NumberField.InfinitePlace K) :
    kpSelectedCoverPlaces S :=
  ⟨Sum.inr w, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩

private local instance (s : FinitePlace K) :
    MeasurableSpace (FiniteCompletion K s) := borel _

private local instance (s : NumberField.InfinitePlace K) :
    MeasurableSpace s.Completion := borel _

private local instance (s : NumberField.InfinitePlace K) :
    BorelSpace s.Completion := ⟨rfl⟩

variable (S : Finset (FinitePlace K)) (q : ArchimedeanPlaceIndex K)
include q

set_option quotPrecheck false

local notation "v₀" q:max => (Sum.inr (P q).place : KTheory.NumberFieldPlace K)
local notation "q₀" q:max => kpSelectedInfiniteCoverPlace S (P q).place
local notation "T" q:max => KPSelectedProductCompletion S (kpSelectedCoverIndex S (q₀ q))

/-- Read the real or complex coordinate of a selected Haar variable. -/
def kpSelectedArchimedeanScalarEquiv : T q ≃ᵐ F q :=
  match q with
  | .inl w => (isometryEquivRealOfIsReal w.property).toHomeomorph.toMeasurableEquiv
  | .inr w => (isometryEquivComplexOfIsComplex w.property).toHomeomorph.toMeasurableEquiv

private theorem kpSelectedArchimedeanScalarEquiv_apply (t : T q) :
    kpSelectedArchimedeanScalarEquiv S q t = (P q).ringEquiv t := by
  cases q <;> rfl

private theorem measurePreserving_kpSelectedArchimedeanScalarEquiv
    (μ : ∀ s : S, Measure (FiniteCompletion K s.val)) :
    MeasurePreserving (kpSelectedArchimedeanScalarEquiv S q)
      (kpSelectedProductHaar S μ (kpSelectedCoverIndex S (q₀ q)))
      (kpArchimedeanScalarMeasure q) := by
  let e := kpSelectedArchimedeanScalarEquiv S q
  refine ⟨e.measurable, ?_⟩
  change (kpSelectedInfiniteHaar (P q).place).map e = _
  have hμ : kpSelectedInfiniteHaar (P q).place = (kpArchimedeanScalarMeasure q).map e.symm := by
    cases q with
    | inl w =>
      change kpSelectedInfiniteHaar w.val = _
      rw [kpSelectedInfiniteHaar, dite_eq_left w.property]
      rfl
    | inr w =>
      change kpSelectedInfiniteHaar w.val = _
      rw [kpSelectedInfiniteHaar, dite_eq_right (not_isReal_iff_isComplex.mpr w.property)]
      rfl
  rw [hμ, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

variable {m : ℕ} {i j : Fin (m + 1)} (hij : i.val + 1 = j.val)

local notation "w" => simpleReflection i j

/-- Use the one real or complex parameter for the unique simple inversion coordinate. -/
def kpSelectedArchimedeanInversionEquiv : T q ≃ᵐ (InversionRoot w → F q) :=
  letI := PositiveSpherical.simpleRootUnique hij
  (kpSelectedArchimedeanScalarEquiv S q).trans (MeasurableEquiv.funUnique _ _).symm

include hij in
private theorem kpSelectedArchimedeanInversionEquiv_apply (t : T q) :
    kpSelectedArchimedeanInversionEquiv S q hij t =
      fun (_ : InversionRoot w) => (P q).ringEquiv t := by
  let := PositiveSpherical.simpleRootUnique hij
  funext a
  simp [kpSelectedArchimedeanInversionEquiv, MeasurableEquiv.funUnique_symm_apply,
    uniqueElim_const, kpSelectedArchimedeanScalarEquiv_apply]

private theorem measurePreserving_kpSelectedArchimedeanInversionEquiv
    (μ : ∀ s : S, Measure (FiniteCompletion K s.val)) :
    MeasurePreserving (kpSelectedArchimedeanInversionEquiv S q hij)
      (kpSelectedProductHaar S μ (kpSelectedCoverIndex S (q₀ q)))
      (Measure.pi fun _ : InversionRoot w => kpArchimedeanScalarMeasure q) := by
  let := PositiveSpherical.simpleRootUnique hij
  convert (measurePreserving_funUnique (kpArchimedeanScalarMeasure q) (InversionRoot w)).symm.comp
    (measurePreserving_kpSelectedArchimedeanScalarEquiv S q μ) using 1
  · rfl
  · exact congrArg (fun inst : Fintype (InversionRoot w) =>
      @Measure.pi _ _ inst _ (fun _ => kpArchimedeanScalarMeasure q)) (Subsingleton.elim _ _)

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "r" => (m + 1)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension
local notation "L" => D.RestrictedLocalCovers
local notation "V" q:max => (P q).coveredFactor p
local notation "Q" q:max => (P q).coveredFactorProjection p
local notation "E₀" q:max => (D.localCocycle (v₀ q)).Extension

set_option quotPrecheck true

private theorem projection_localEmbedding_archimedean (y : E₀ q) :
    p (D.localEmbedding (v₀ q) y) =
      (P q).inclusion r (Matrix.GeneralLinearGroup.map (P q).ringEquiv.toRingHom y.right) := by
  apply kpAdelicGL_ext
  intro v
  by_cases hv : v = v₀ q
  · subst v
    rw [kpAdelicGLEval_projection_localEmbedding_self, kpAdelicGLEval_inclusion_self]
    apply Units.ext
    ext a b
    exact ((P q).ringEquiv.symm_apply_apply _).symm
  · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D hv, kpAdelicGLEval_inclusion_of_ne _ _ _ hv]

/-- Embed a selected local lift in the subgroup supported over its archimedean place. -/
def kpSelectedArchimedeanEmbedding : E₀ q →* V q :=
  (D.localEmbedding (v₀ q)).codRestrict (V q) (fun y =>
    ⟨_, (projection_localEmbedding_archimedean q D y).symm⟩)

@[simp] theorem kpSelectedArchimedeanEmbedding_val (y : E₀ q) :
    (kpSelectedArchimedeanEmbedding q D y : E) = D.localEmbedding (v₀ q) y := rfl

theorem projection_kpSelectedArchimedeanEmbedding (y : E₀ q) :
    (Q q) (kpSelectedArchimedeanEmbedding q D y) =
      Matrix.GeneralLinearGroup.map (P q).ringEquiv.toRingHom y.right := by
  change (P q).component (p (D.localEmbedding (v₀ q) y)) = _
  rw [projection_localEmbedding_archimedean q D, ArchimedeanPlaceModel.component_inclusion]

omit [Field K] [NumberField K] q in
private theorem additivePow_surjective {R : Type*} [Field R] [CharZero R] :
    Function.Surjective (fun a : Multiplicative R => a ^ n) := by
  intro a
  refine ⟨Multiplicative.ofAdd (a.toAdd / n), Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_pow]
  change n • (a.toAdd / n : R) = a.toAdd
  rw [nsmul_eq_mul, mul_comm]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))

omit [Field K] [NumberField K] q in
private theorem map_upperTransvection_val {R S' : Type*} [Field R] [Field S']
    (e : R →+* S') (hij' : i < j) (s : Multiplicative R) :
    Matrix.GeneralLinearGroup.map e (upperTransvectionHom hij' s).val =
      (upperTransvectionHom hij' (Multiplicative.ofAdd (e s.toAdd))).val := by
  apply Units.ext
  ext a b
  change e (Matrix.transvection i j s.toAdd a b) =
    Matrix.transvection i j (e s.toAdd) a b
  simp only [Matrix.transvection, Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  congr 1 <;> split <;> simp

set_option maxHeartbeats 700000 in
private theorem archimedeanRootLift_hom_eq (hlt : i < j) :
    (kpSelectedArchimedeanEmbedding q D).comp
        ((kpLocalUpperUnipotentLift D hA (v₀ q)).comp (upperTransvectionHom hlt)) =
      (kpArchimedeanUpperSplitting D hA q).comp ((upperTransvectionHom hlt).comp
        (P q).ringEquiv.toAddMonoidHom.toMultiplicative) := by
  let : CharZero (placeCompletion K (v₀ q)) := charZero_of_injective_algebraMap
    (algebraMap K (placeCompletion K (v₀ q))).injective
  apply MonoidHom.ext
  intro z
  obtain ⟨s, rfl⟩ := additivePow_surjective (n := n) (R := placeCompletion K (v₀ q)) z
  rw [map_pow, map_pow]
  apply pow_eq_of_map_eq_of_central_kernel n (Q q)
    ((P q).coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
    ((P q).coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA))
  simp only [MonoidHom.comp_apply, projection_kpSelectedArchimedeanEmbedding,
    projection_kpArchimedeanUpperSplitting]
  change Matrix.GeneralLinearGroup.map (P q).ringEquiv.toRingHom
    (projection (D.localCocycle (v₀ q)) (kpLocalUpperUnipotentLift D hA (v₀ q)
      (upperTransvectionHom hlt s))) =
    (upperTransvectionHom hlt (Multiplicative.ofAdd ((P q).ringEquiv s.toAdd))).val
  rw [projection_kpLocalUpperUnipotentLift]
  exact map_upperTransvection_val (P q).ringEquiv.toRingHom hlt s

private theorem archimedeanRootLift_eq (t : T q) :
    kpSelectedArchimedeanEmbedding q D (kpLocalUpperUnipotentLift D hA (v₀ q)
      (upperTransvectionHom (PositiveSpherical.lt_of_succ hij) (Multiplicative.ofAdd t))) =
    kpArchimedeanUpperSplitting D hA q
      (upperTransvectionHom (PositiveSpherical.lt_of_succ hij) (Multiplicative.ofAdd ((P q).ringEquiv t))) :=
  DFunLike.congr_fun (archimedeanRootLift_hom_eq q D hA (PositiveSpherical.lt_of_succ hij))
    (Multiplicative.ofAdd (t : placeCompletion K (v₀ q)))

/-- The selected archimedean coordinate conversion preserves Haar measure and carries
the weighted local kernel to the covered simple intertwining kernel. -/
def KPArchimedeanSelectedLocalIntegralStatement : Prop :=
  ∀ (μ : ∀ s : S, Measure (FiniteCompletion K s.val)),
    let e := kpSelectedArchimedeanInversionEquiv S q hij
    MeasurePreserving e (kpSelectedProductHaar S μ (kpSelectedCoverIndex S (q₀ q)))
      (Measure.pi fun _ : InversionRoot w => kpArchimedeanScalarMeasure q) ∧
    ∀ (ν : Fin r → ℂ) (a x : L) (φ : E₀ q → ℂ) (ψ : E → ℂ),
      (∀ y, kpLocalHeightCharacter D ν (v₀ q) y * φ y = ψ (D.localEmbedding (v₀ q) y)) →
      kpAdjacentSelectedLocalKernel D hA S ν w a x (q₀ q) φ =
        kpCoveredLocalIntertwiningIntegrand (kpArchimedeanUpperSplitting D hA q) (V q).subtype w
          (kpSelectedArchimedeanEmbedding q D (a (v₀ q))) ψ (D.localEmbedding (v₀ q) (x (v₀ q))) ∘ e

theorem kpArchimedeanSelectedLocalIntegral : KPArchimedeanSelectedLocalIntegralStatement S q hij D hA := by
  intro μ e
  refine ⟨measurePreserving_kpSelectedArchimedeanInversionEquiv S q hij μ, ?_⟩
  intro ν a x φ ψ hψ
  funext t
  let hlt := PositiveSpherical.lt_of_succ hij
  have hlocal :
      borelMatrixUpperUnipotent (weylInversionMatrix w
        (fun _ => (t : placeCompletion K (v₀ q)))) =
      upperTransvectionHom hlt (Multiplicative.ofAdd t) := by
    apply Subtype.ext
    apply Units.ext
    exact borelMatrixUpperUnipotent_simpleReflection hij _
  change kpIntertwiningLocalFactor D hA ν w a x (v₀ q) φ (fun _ => t) =
    kpCoveredLocalIntertwiningIntegrand (kpArchimedeanUpperSplitting D hA q) (V q).subtype w
      (kpSelectedArchimedeanEmbedding q D (a (v₀ q))) ψ (D.localEmbedding (v₀ q) (x (v₀ q))) (e t)
  simp only [kpIntertwiningLocalFactor, hψ, hlocal, kpCoveredLocalIntertwiningIntegrand]
  have hmodel :
      (⟨((inversionCoordinates w).symm (e t)).val, inversionUnipotent_le_upperUnipotent w
        ((inversionCoordinates w).symm (e t)).property⟩ : upperUnipotent r (F q)) =
      upperTransvectionHom hlt (Multiplicative.ofAdd ((P q).ringEquiv t)) := by
    apply Subtype.ext
    apply Units.ext
    ext b c
    change ((inversionCoordinates w).symm (e t)).val.val b c =
      Matrix.transvection i j ((P q).ringEquiv t) b c
    have he : e t = fun _ => (P q).ringEquiv t := kpSelectedArchimedeanInversionEquiv_apply S q hij t
    rw [he, inversionCoordinates_symm_entry]
    by_cases hroot : IsInversionRoot w (b, c)
    · rw [dite_eq_left hroot]
      obtain ⟨hb, hc⟩ := (PositiveSpherical.isInversionRoot_simpleReflection_iff hij).mp hroot
      subst b
      subst c
      simp [Matrix.transvection, Matrix.add_apply, hlt.ne]
    · have h' : ¬ (i = b ∧ j = c) := fun h' =>
        hroot ((PositiveSpherical.isInversionRoot_simpleReflection_iff hij).mpr ⟨h'.1.symm, h'.2.symm⟩)
      simp [hroot, h', Matrix.transvection, Matrix.add_apply, Matrix.one_apply]
  rw [hmodel, ← archimedeanRootLift_eq S q hij D hA t, map_mul, map_mul]
  rfl

end Langlands.KazhdanPatterson
