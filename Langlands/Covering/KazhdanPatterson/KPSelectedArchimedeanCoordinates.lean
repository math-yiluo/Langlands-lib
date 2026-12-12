import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceUpperLift
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntertwiningIntegralComparison
import Langlands.Covering.KazhdanPatterson.KPSectionAverageSelectedTensor
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport

/-! # Archimedean coordinates of the selected intertwining integral -/

noncomputable section

open NumberField MeasureTheory Langlands.KTheory Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Archimedean
open Langlands.NormalizedTwoCocycle.Extension (projection projection_surjective)
open Langlands.Global.AdelicGindikinKarpelevich (inversionEquiv)
open scoped Classical RestrictedProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open private kpAdelicGLEval_inr_eq_completionComponent from
  Langlands.Covering.KazhdanPatterson.KPSectionAverageSelectedTensor
open private borelMatrixUpperUnipotent_weylInversionMatrix from
  Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntertwiningIntegralComparison

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)

local notation "r" => (m + 1)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "W" => Equiv.Perm (Fin r)
local notation "I(" w ")" => permutationInversions r w
local notation "V" => KTheory.NumberFieldPlace K

/-- Every component of a restricted local family lifting the inverse rational
permutation projects to the corresponding inverse local permutation. -/
theorem kpSelectedWeylLift_projection (w : W) (a : D.RestrictedLocalCovers)
    (ha : p (D.coverMap a) = (AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K w))⁻¹)
    (q : V) :
    (a q).right = (permutation r (placeCompletion K q) w)⁻¹ := by
  rw [← kpAdelicGLEval_projection_coverMap D a q, ha, map_inv, kpAdelicGLEval_rational]
  congr 1
  apply Units.ext
  ext i j
  rw [GeneralLinear.permutation_entry]
  change algebraMap K (placeCompletion K q) (GroupScheme.GeneralLinear.permMatrix K w i j) = _
  simp only [GroupScheme.GeneralLinear.permMatrix, Matrix.of_apply, eq_comm (a := i)]
  split_ifs
  · exact map_one _
  · exact map_zero _

variable {L : Type} [RCLike L] (P : ArchimedeanPlaceModel K L)

local notation "qᵥ" => (Sum.inr P.place : V)
local notation "Eᵥ" => (D.localCocycle qᵥ).Extension
local notation "Wᵥ" => P.coveredFactor p
local notation "πᵥ" => P.coveredFactorProjection p
local notation "ιᵥ" => Wᵥ.subtype

theorem kpArchimedeanLocalEmbedding_projection (a : Eᵥ) :
    p (D.localEmbedding qᵥ a) =
      P.inclusion r (Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom a.right) := by
  let g := Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom a.right
  change p (D.localEmbedding qᵥ a) = P.inclusion r g
  apply kpAdelicGL_ext
  intro q
  cases q with
  | inl v =>
    rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (by simp)]
    exact (kpAdelicGLEval_ofInfinite_inl v _).symm
  | inr v =>
    rcases eq_or_ne v P.place with hv | hv
    · subst v
      rw [kpAdelicGLEval_projection_localEmbedding_self, kpAdelicGLEval_inr_eq_completionComponent]
      apply Units.ext
      ext i j
      apply P.ringEquiv.injective
      exact (congrArg (fun z : GeneralLinear r L => z i j) (P.component_inclusion g)).symm
    · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (fun h => hv (Sum.inr.inj h)),
        kpAdelicGLEval_inr_eq_completionComponent, P.completionComponent_inclusion_of_ne _ hv]

/-- A lift at one archimedean place gives an element of the corresponding
covered adelic factor. -/
def kpArchimedeanLocalEmbedding : Eᵥ →* Wᵥ :=
  (D.localEmbedding qᵥ).codRestrict Wᵥ fun a =>
    ⟨_, (kpArchimedeanLocalEmbedding_projection D P a).symm⟩

theorem kpArchimedeanLocalEmbedding_project (a : Eᵥ) :
    πᵥ (kpArchimedeanLocalEmbedding D P a) =
      Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom a.right := by
  change P.component (p (D.localEmbedding qᵥ a)) = _
  rw [kpArchimedeanLocalEmbedding_projection D P, P.component_inclusion]

theorem kpArchimedeanLocalEmbedding_WeylLift (w : W) (a : D.RestrictedLocalCovers)
    (ha : p (D.coverMap a) = (AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K w))⁻¹) :
    πᵥ (kpArchimedeanLocalEmbedding D P (a qᵥ)) = (permutation r L w)⁻¹ := by
  rw [kpArchimedeanLocalEmbedding_project, kpSelectedWeylLift_projection D w a ha, map_inv]
  congr 1
  apply Units.ext
  ext i j
  change P.ringEquiv ((permutation r (placeCompletion K qᵥ) w) i j) = _
  simp only [GeneralLinear.permutation_entry]
  split_ifs
  · exact map_one _
  · exact map_zero _

private def kpUpperUnipotentToCompletion : upperUnipotent r L →* upperUnipotent r (placeCompletion K qᵥ) :=
  ((Matrix.GeneralLinearGroup.map P.ringEquiv.symm.toRingHom).comp
    (upperUnipotent r L).subtype).codRestrict _ fun a => by
      constructor
      · intro i j hij
        change P.ringEquiv.symm (a.val i j) = 0
        rw [a.property.1 hij, map_zero]
      · intro i
        change P.ringEquiv.symm (a.val i i) = 1
        rw [a.property.2 i, map_one]

variable (hA : ∀ a : A, a ^ n = 1)

/-- The canonical upper lifts agree in the adelic factor and in the local
cocycle coordinates of an archimedean place. -/
def kpSelectedArchimedeanUpperLift : upperUnipotent r L →* Wᵥ :=
  (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : L) ≠ 0) πᵥ
    (P.coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D))
    (P.coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
    (P.coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA))).default.val

theorem kpSelectedArchimedeanUpperLift_project (a : upperUnipotent r L) :
    πᵥ (kpSelectedArchimedeanUpperLift D P hA a) = a.val :=
  (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : L) ≠ 0) πᵥ
    (P.coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D))
    (P.coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
    (P.coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA))).default.property a

/-- Transfer the inversion coordinates from the real or complex chart to the
completion and compare their canonical lifts. -/
theorem kpSelectedArchimedeanUpperLift_coordinates (w : W) (X : InversionRoot w → L) :
    kpArchimedeanLocalEmbedding D P (kpLocalUpperUnipotentLift D hA qᵥ
      (borelMatrixUpperUnipotent (weylInversionMatrix w
        (fun i : I(w⁻¹) => P.ringEquiv.symm (X ((inversionEquiv w).symm i)))))) =
    kpSelectedArchimedeanUpperLift D P hA
      ⟨((inversionCoordinates w).symm X).val,
        inversionUnipotent_le_upperUnipotent w ((inversionCoordinates w).symm X).property⟩ := by
  let j := kpArchimedeanLocalEmbedding D P
  let fromL := kpUpperUnipotentToCompletion P (m := m)
  let transported := j.comp ((kpLocalUpperUnipotentLift D hA qᵥ).comp fromL)
  have hproj (a : upperUnipotent r L) : πᵥ (transported a) = a.val := by
    change πᵥ (j (kpLocalUpperUnipotentLift D hA qᵥ (fromL a))) = a.val
    rw [kpArchimedeanLocalEmbedding_project]
    change Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom
      (projection (D.localCocycle qᵥ) (kpLocalUpperUnipotentLift D hA qᵥ (fromL a))) = a.val
    rw [projection_kpLocalUpperUnipotentLift]
    apply Units.ext
    ext i j
    exact P.ringEquiv.apply_symm_apply _
  have hsplit : transported = kpSelectedArchimedeanUpperLift D P hA := by
    let spl := glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : L) ≠ 0) πᵥ
      (P.coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D))
      (P.coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
      (P.coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA))
    exact congrArg Subtype.val (spl.uniq ⟨transported, hproj⟩)
  rw [← hsplit]
  change j (kpLocalUpperUnipotentLift D hA qᵥ _) = j (kpLocalUpperUnipotentLift D hA qᵥ _)
  congr 2
  rw [borelMatrixUpperUnipotent_weylInversionMatrix]
  apply Subtype.ext
  apply Units.ext
  ext i j
  change ((inversionCoordinates w).symm (fun a =>
        P.ringEquiv.symm (X ((inversionEquiv w).symm (inversionEquiv w a))))).val i j =
      P.ringEquiv.symm (((inversionCoordinates w).symm X).val i j)
  rw [inversionCoordinates_symm_entry, inversionCoordinates_symm_entry]
  split_ifs with h h'
  · rw [Equiv.symm_apply_apply]
  · exact (map_one _).symm
  · exact (map_zero _).symm

end Langlands.KazhdanPatterson
