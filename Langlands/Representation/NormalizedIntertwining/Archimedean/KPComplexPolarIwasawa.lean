import Langlands.Covering.KazhdanPatterson.CoordinateComposition
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.KazhdanPatterson.KPEisensteinAdelicCoroot
import Langlands.Global.ArchimedeanPlaceRootFactors
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarIwasawaLift

/-! # The complex polar Iwasawa chart in the Kazhdan–Patterson cover -/

noncomputable section

open Filter NumberField Set CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global
open Langlands.Archimedean
open Langlands.Archimedean.ComplexUnitary (chartRadius chartRadius_pos chartNormSq)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction
set_option autoImplicit false

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

section ArchimedeanFactors

variable {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel K 𝕜)

/-- The positive real scalar as a unit in the archimedean field. -/
def archimedeanPositiveUnit (𝕜 : Type) [RCLike 𝕜] (x : Ioi (0 : ℝ)) : 𝕜ˣ :=
  Units.mk0 ((x : ℝ) : 𝕜) (RCLike.ofReal_ne_zero.mpr x.property.ne')

private theorem continuous_archimedeanPositiveUnit :
    Continuous (archimedeanPositiveUnit 𝕜) :=
  Units.isEmbedding_val₀.continuous_iff.mpr (RCLike.continuous_ofReal.comp continuous_subtype_val)

/-- The unit of real power `x ^ ((n : ℝ)⁻¹)` in the archimedean field.
For positive `n` this is the positive `n`-th root. At `n = 0` the unit is `1`. -/
def archimedeanPositiveRootUnit (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (x : Ioi (0 : ℝ)) : 𝕜ˣ :=
  archimedeanPositiveUnit 𝕜 ⟨(x : ℝ) ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos x.property _⟩

omit [NeZero n] in
private theorem continuous_archimedeanPositiveRootUnit :
    Continuous (archimedeanPositiveRootUnit 𝕜 n) :=
  continuous_archimedeanPositiveUnit.comp
    ((Real.continuous_rpow_const (by positivity)).comp continuous_subtype_val |>.subtype_mk _)

@[simp]
theorem archimedeanPositiveRootUnit_pow (x : Ioi (0 : ℝ)) :
    archimedeanPositiveRootUnit 𝕜 n x ^ n = archimedeanPositiveUnit 𝕜 x := by
  apply Units.ext
  change (((((x : ℝ) ^ ((n : ℝ)⁻¹)) : ℝ) : 𝕜) ^ n) = ((x : ℝ) : 𝕜)
  rw [← RCLike.ofReal_pow, Real.rpow_inv_natCast_pow x.property.le (NeZero.ne n)]

/-- The power-center lift of the positive coroot supported at one infinite place. -/
def kpPlacePositiveCoroot (c : ℤ) {i j : Fin r} (hij : i ≠ j) (x : Ioi (0 : ℝ)) :
    kpPowerCenterPreimage D c :=
  kpAdelicPowerCoroot D c hij (P.unitIdele (archimedeanPositiveRootUnit 𝕜 n x))

theorem kpPlacePositiveCoroot_projects (c : ℤ) {i j : Fin r} (hij : i ≠ j)
    (x : Ioi (0 : ℝ)) :
    p (kpPlacePositiveCoroot D P c hij x) = diagonalMatrixUnits (Adeles K)
      (kpAdelicCorootCoordinates i j (P.unitIdele (archimedeanPositiveUnit 𝕜 x))) := by
  change p (kpAdelicCorootLift D hij (P.unitIdele (archimedeanPositiveRootUnit 𝕜 n x) ^ n)) = _
  rw [kpAdelicCorootLift_projects, ← map_pow, archimedeanPositiveRootUnit_pow]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
theorem continuous_kpPlacePositiveCoroot (hA : ∀ a : A, a ^ n = 1)
    (c : ℤ) {i j : Fin r} (hij : i ≠ j) :
    letI := D.adelicTopology
    Continuous (kpPlacePositiveCoroot D P c hij) := by
  let _ := D.adelicTopology
  exact (continuous_kpAdelicPowerCoroot D c hOpen hπ hA hij).comp
    (P.unitIdele.continuous_toFun.comp continuous_archimedeanPositiveRootUnit)

end ArchimedeanFactors

private theorem inclusion_coordinate_transvection {𝕜 : Type} [RCLike 𝕜]
    (P : ArchimedeanPlaceModel K 𝕜) (e : Fin 2 ↪ Fin r) {i j : Fin 2} (hij : i ≠ j) (x : 𝕜) :
    P.inclusion r (glCoordinateEmbedding e (Langlands.GeneralLinear.transvectionUnit i j hij x)) =
      transvectionUnit (e.injective.ne hij) (P.rootAdele x) := by
  have he : glCoordinateEmbedding e (Langlands.GeneralLinear.transvectionUnit i j hij x) =
      transvectionUnit (e.injective.ne hij) x := by
    apply Units.ext
    rw [coe_transvectionUnit]
    exact coordinateMatrixEmbedding_transvection e i j x
  rw [he, P.inclusion_transvectionUnit]

private theorem inclusion_coordinate_coroot {𝕜 : Type} [RCLike 𝕜]
    (P : ArchimedeanPlaceModel K 𝕜) (e : Fin 2 ↪ Fin r) (a : 𝕜ˣ) :
    P.inclusion r (glCoordinateEmbedding e (Langlands.GeneralLinear.Iwasawa.diagonalUnits ![a⁻¹, a])) =
      diagonalMatrixUnits (Adeles K) (kpAdelicCorootCoordinates (e 1) (e 0) (P.unitIdele a)) := by
  rw [glCoordinateEmbedding_diagonalUnits]
  have he (d : Fin r → 𝕜ˣ) : Langlands.GeneralLinear.Iwasawa.diagonalUnits d =
      diagonalMatrixUnits 𝕜 d := Units.ext rfl
  rw [he, P.inclusion_diagonalMatrixUnits]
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

private theorem complexGLTwoUnipotent_eq_transvection (z : ℂ) :
    complexGLTwoUnipotent z = Langlands.GeneralLinear.transvectionUnit 0 1 (by decide) z := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexGLTwoUnipotent, Langlands.GeneralLinear.transvectionUnit,
    Matrix.transvection, Matrix.add_apply]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- The adelic projection, expressed in adelic matrix coordinates, is a covering map. -/
theorem kpNumberFieldAdelicProjection_isCoveringMap :
    @IsCoveringMap _ _ D.adelicTopology _ p := by
  let _ := D.adelicTopology
  have h := (kpCoverProjection_isCoveringMap D hOpen hπ).homeomorph_comp
    (GeneralLinearGroupPoints.adelicHomeomorph K r).toHomeomorph
  convert h using 1
  funext g
  exact ((GeneralLinearGroupPoints.adelicEquiv K r).apply_symm_apply (p g)).symm

include hOpen hπ in
/-- In the complex polar chart, the lifted noncompact section argument is the product of
    the positive power-center coroot, the upper transvection, and the lifted signed
    compact factor. The Weyl lift may be prescribed. -/
theorem exists_kpComplexPolarIwasawaLift
    (hA : ∀ a : A, a ^ n = 1) (c : ℤ)
    (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin r)
    (W₀ : E) (hW₀ : p W₀ = complexPlaceRankOne w e complexGLTwoWeyl) :
    letI := D.adelicTopology
    let P := ArchimedeanPlaceModel.ofIsComplex w.property
    let hij : e 0 ≠ e 1 := e.injective.ne (by decide)
    ∃ L : C(ℝ × ℝ, E),
      (∀ x, p (L x) = AdelicGL.ofInfinite K r ((archimedeanGLCoordinates K r).symm
        (complexPlaceSignedPolarCompact w e x))) ∧
      ∀ s θ : ℝ, 0 < s →
        let z := Complex.polarCoord.symm (s, θ)
        W₀ * kpAdelicTransvectionLift D hij (P.rootAdele z) =
          (kpPlacePositiveCoroot D P c hij.symm ⟨chartRadius z, chartRadius_pos z⟩ : E) *
            (kpAdelicTransvectionLift D hij (P.rootAdele (starRingEnd ℂ z)) *
              L (radialParameter s, θ)) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  let P := ArchimedeanPlaceModel.ofIsComplex w.property
  let hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  let U : C(ℂ, E) := ⟨fun z => kpAdelicTransvectionLift D hij (P.rootAdele z),
    (continuous_kpAdelicTransvectionLift D hOpen hπ hA hij).comp P.continuous_rootAdele⟩
  let W : C(ℂ, E) := ⟨fun z => W₀ * U z, continuous_const.mul U.continuous⟩
  let N : C(ℂ, E) := ⟨fun z => U (starRingEnd ℂ z),
    U.continuous.comp Complex.continuous_conj⟩
  let R (z : ℂ) : Ioi (0 : ℝ) := ⟨chartRadius z, chartRadius_pos z⟩
  have hR : Continuous R := by
    apply Continuous.subtype_mk
    unfold chartRadius chartNormSq
    fun_prop
  let H : C(ℂ, E) := ⟨fun z => (kpPlacePositiveCoroot D P c hij.symm (R z) : E),
    continuous_subtype_val.comp ((continuous_kpPlacePositiveCoroot D P hOpen hπ hA c hij.symm).comp hR)⟩
  have hU (z : ℂ) : p (U z) = complexPlaceRankOne w e (complexGLTwoUnipotent z) := by
    change p (kpAdelicTransvectionLift D hij (P.rootAdele z)) =
      P.inclusion r (glCoordinateEmbedding e (complexGLTwoUnipotent z))
    rw [kpAdelicTransvectionLift_projects, complexGLTwoUnipotent_eq_transvection,
      inclusion_coordinate_transvection]
  have hW (z : ℂ) : p (W z) = complexPlaceRankOne w e (ComplexGLTwoNoncompact.wn z) := by
    change p (W₀ * U z) = _
    rw [map_mul, hW₀, hU, ← map_mul, ComplexGLTwoNoncompact.weyl_mul_unipotent]
  have hN (z : ℂ) : p (N z) = complexPlaceRankOne w e (chartTransvection z) := by
    change p (U (starRingEnd ℂ z)) = _
    rw [hU, complexGLTwoUnipotent_eq_transvection]
    rfl
  have hH (z : ℂ) : p (H z) = complexPlaceRankOne w e (chartDiagonal z) := by
    let a := archimedeanPositiveUnit ℂ (R z)
    change p (kpPlacePositiveCoroot D P c hij.symm (R z)) =
      P.inclusion r (glCoordinateEmbedding e (Langlands.GeneralLinear.Iwasawa.diagonalUnits ![a⁻¹, a]))
    rw [kpPlacePositiveCoroot_projects, inclusion_coordinate_coroot]
  exact exists_complexPlacePolarIwasawaLift w e
    (kpNumberFieldAdelicProjection_isCoveringMap D hOpen hπ) hW hH hN

end Langlands.KazhdanPatterson
