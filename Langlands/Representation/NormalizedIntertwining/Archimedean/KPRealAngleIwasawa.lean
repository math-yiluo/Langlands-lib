import Langlands.Representation.NormalizedIntertwining.Archimedean.KPComplexPolarIwasawa
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealAngleIwasawa

/-! # The real angle Iwasawa chart in the Kazhdan–Patterson cover -/

noncomputable section

open Filter NumberField Set CategoryTheory AlgebraicGeometry
open scoped Classical ContDiff Matrix.Norms.Operator CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global
open Langlands.Covering.GenuineAutomorphic
open Langlands.Archimedean.RealSwapLandingRankOne (cotan)
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "J" => Ioo (0 : ℝ) Real.pi
local notation "h01" => (zero_ne_one : (0 : Fin 2) ≠ 1)

/-- Insertion of the rank-two block at one real place of the adelic group. -/
def realPlaceRankOne (w : {w : NumberField.InfinitePlace K // w.IsReal}) (e : Fin 2 ↪ Fin r) :
    Langlands.GeneralLinear 2 ℝ →* AdelicGL K r :=
  ((ArchimedeanPlaceModel.ofIsReal w.property).inclusion r).comp (glCoordinateEmbedding e)

/-- The positive coroot coordinate attached to an angle in the open interval. -/
def realAngleRadius (θ : J) : Ioi (0 : ℝ) :=
  ⟨(Real.sin θ)⁻¹, inv_pos.mpr (Real.sin_pos_of_mem_Ioo θ.property)⟩

theorem continuous_realAngleRadius : Continuous realAngleRadius :=
  ((Real.continuous_sin.comp continuous_subtype_val).inv₀
    (fun θ => (Real.sin_pos_of_mem_Ioo θ.property).ne')).subtype_mk _

variable (w : {w : NumberField.InfinitePlace K // w.IsReal}) (e : Fin 2 ↪ Fin r)

local notation "P" => ArchimedeanPlaceModel.ofIsReal w.property

private theorem realPlaceRankOne_transvection (x : ℝ) :
    realPlaceRankOne w e (Langlands.GeneralLinear.transvectionUnit 0 1 h01 x) =
      transvectionUnit (e.injective.ne h01) ((P).rootAdele x) := by
  have he : glCoordinateEmbedding e (Langlands.GeneralLinear.transvectionUnit 0 1 h01 x) =
      transvectionUnit (e.injective.ne h01) x := by
    apply Units.ext
    rw [coe_transvectionUnit]
    exact coordinateMatrixEmbedding_transvection e 0 1 x
  exact (congrArg ((P).inclusion r) he).trans ((P).inclusion_transvectionUnit _ _)

private theorem realPlaceRankOne_angleDiagonal (θ : J) :
    realPlaceRankOne w e (angleDiagonal θ (Real.sin_pos_of_mem_Ioo θ.property).ne') =
      diagonalMatrixUnits (Adeles K)
        (kpAdelicCorootCoordinates (e 1) (e 0)
          ((P).unitIdele (archimedeanPositiveUnit ℝ (realAngleRadius θ)))) := by
  let a := archimedeanPositiveUnit ℝ (realAngleRadius θ)
  have ha : Units.mk0 (Real.sin θ) (Real.sin_pos_of_mem_Ioo θ.property).ne' = a⁻¹ := by
    apply Units.ext
    change Real.sin θ = ((Real.sin θ)⁻¹)⁻¹
    rw [inv_inv]
  change (P).inclusion r (glCoordinateEmbedding e (angleDiagonal θ _)) =
    diagonalMatrixUnits (Adeles K) (kpAdelicCorootCoordinates (e 1) (e 0) ((P).unitIdele a))
  rw [angleDiagonal, ha, inv_inv, glCoordinateEmbedding_diagonalUnits]
  have he (d : Fin r → ℝˣ) : Langlands.GeneralLinear.Iwasawa.diagonalUnits d =
      diagonalMatrixUnits ℝ d := Units.ext rfl
  rw [he, (P).inclusion_diagonalMatrixUnits]
  congr 1
  funext k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    rw [coordinateDiagonalParameters_inside]
    fin_cases i <;> simp [kpAdelicCorootCoordinates, e.injective.eq_iff]
  · rw [coordinateDiagonalParameters_outside e _ hk]
    have h₀ : k ≠ e 0 := fun h => hk ⟨0, h.symm⟩
    have h₁ : k ≠ e 1 := fun h => hk ⟨1, h.symm⟩
    simp [kpAdelicCorootCoordinates, h₀, h₁]

section Lift

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- The lifted signed rotation is normalized to factor a prescribed Weyl lift
    times the canonical upper transvection throughout the cotangent chart. -/
theorem exists_kpRealAngleIwasawaLift
    (hA : ∀ a : A, a ^ n = 1) (c : ℤ)
    (W₀ : E) (hW₀ : p W₀ = realPlaceRankOne w e angleWeyl) :
    letI := D.adelicTopology
    let hij : e 0 ≠ e 1 := e.injective.ne h01
    ∃ L : C(ℝ, E),
      (∀ θ, p (L θ) = realPlaceRankOne w e (angleCompact θ)) ∧
      ∀ θ : J,
        let N := kpAdelicTransvectionLift D hij ((P).rootAdele (cotan θ))
        W₀ * N = (kpPlacePositiveCoroot D P c hij.symm (realAngleRadius θ) : E) * (N * L θ) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  let hij : e 0 ≠ e 1 := e.injective.ne h01
  let U (θ : J) := kpAdelicTransvectionLift D hij ((P).rootAdele (cotan θ))
  let H (θ : J) := (kpPlacePositiveCoroot D P c hij.symm (realAngleRadius θ) : E)
  let V (θ : J) := (U θ)⁻¹ * ((H θ)⁻¹ * (W₀ * U θ))
  let chart : C(ℝ, ArchimedeanGL K r) :=
    ⟨realPlaceAngleCompact w e, (contMDiff_realPlaceAngleCompact w e).continuous⟩
  have hU (θ : J) :
      p (U θ) = realPlaceRankOne w e (Langlands.GeneralLinear.transvectionUnit 0 1 h01 (cotan θ)) := by
    simp only [U, kpAdelicTransvectionLift_projects, realPlaceRankOne_transvection]
  have hH (θ : J) :
      p (H θ) = realPlaceRankOne w e (angleDiagonal θ (Real.sin_pos_of_mem_Ioo θ.property).ne') := by
    simp only [H, kpPlacePositiveCoroot_projects, realPlaceRankOne_angleDiagonal]
  have hV (θ : J) : p (V θ) =
      AdelicGL.ofInfinite K r ((archimedeanGLCoordinates K r).symm (chart θ)) := by
    simp only [V, map_mul, map_inv, hU, hH, hW₀]
    rw [← map_mul, angleWeyl_mul_transvection_eq_iwasawa (Real.sin_pos_of_mem_Ioo θ.property).ne',
      map_mul, map_mul, inv_mul_cancel_left, inv_mul_cancel_left]
    rfl
  have hCotan : Continuous (fun θ : J => cotan θ) :=
    (Real.continuous_cos.comp continuous_subtype_val).div
      (Real.continuous_sin.comp continuous_subtype_val)
      (fun θ => (Real.sin_pos_of_mem_Ioo θ.property).ne')
  have hUc : Continuous U :=
    (continuous_kpAdelicTransvectionLift D hOpen hπ hA hij).comp
      ((P).continuous_rootAdele.comp hCotan)
  have hHc : Continuous H :=
    continuous_subtype_val.comp
      ((continuous_kpPlacePositiveCoroot D P hOpen hπ hA c hij.symm).comp continuous_realAngleRadius)
  have hVc : Continuous V := hUc.inv.mul (hHc.inv.mul (continuous_const.mul hUc))
  let θ₀ : J := ⟨Real.pi / 2, Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
  let hp := kpNumberFieldAdelicProjection_isCoveringMap D hOpen hπ
  let L := archimedeanChartLift hp chart (θ₀ : ℝ) (V θ₀) (hV θ₀)
  have hL (θ : ℝ) : p (L θ) =
      AdelicGL.ofInfinite K r ((archimedeanGLCoordinates K r).symm (chart θ)) :=
    projection_archimedeanChartLift hp chart (θ₀ : ℝ) (V θ₀) (hV θ₀) θ
  let : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioo
  have hEq : V = fun θ : J => L θ := by
    refine hp.eq_of_comp_eq hVc (L.continuous.comp continuous_subtype_val) ?_ θ₀ ?_
    · funext θ
      exact (hV θ).trans (hL θ).symm
    · exact (archimedeanChartLift_basepoint hp chart (θ₀ : ℝ) (V θ₀) (hV θ₀)).symm
  refine ⟨L, hL, fun θ => ?_⟩
  change W₀ * U θ = H θ * (U θ * L θ)
  rw [← congrFun hEq θ]
  simp [V]

end Lift

/-- Smooth sections give smooth real-angle amplitudes after evaluating at a
    fixed right translate of the lifted chart. -/
theorem contDiff_kpRealAngleLift_amplitude
    [TopologicalSpace E] [IsTopologicalGroup E] (L : C(ℝ, E))
    (hL : ∀ θ, p (L θ) = realPlaceRankOne w e (angleCompact θ))
    {φ : E → ℂ} (hφ : IsArchimedeanSmooth p φ) (g : E) :
    ContDiff ℝ ∞ (fun θ => φ (L θ * g)) := by
  rw [← contDiffOn_univ]
  have h := (hφ.rightTranslation g).contDiffOn_comp_archimedeanLift isOpen_univ
    (contMDiff_realPlaceAngleCompact w e).contMDiffOn L.continuous.continuousOn
    (fun θ _ => hL θ) (1 : E)
  change ContDiffOn ℝ ∞ (fun θ => φ (1 * L θ * g)) univ at h
  simpa only [one_mul] using h

end Langlands.KazhdanPatterson
