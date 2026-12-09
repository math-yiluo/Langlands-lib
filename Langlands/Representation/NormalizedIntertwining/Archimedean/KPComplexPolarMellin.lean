import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarAmplitudeMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPArchimedeanCorootWeights

/-! # The Mellin kernel of a complex-place Kazhdan–Patterson intertwining integral -/

noncomputable section

open Filter MeasureTheory NumberField Set
open scoped Classical ContDiff Matrix Real

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean (unitaryCompact mem_unitaryCompact_iff complexGLTwoWeyl)
open Langlands.Archimedean.ComplexUnitary (chartRadius chartRadius_pos chartNormSq)
open Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear (blockUnipotent blockUnipotent_val)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (standardCompact)
open Langlands.Global.RankinSelbergGlobal (complexPlaceGL)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.TruncatedMellin (denominator)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- Inserting a matrix block with identity on the complement preserves unitarity. -/
theorem glCoordinateEmbedding_mem_unitaryCompact {𝕜 : Type*} [RCLike 𝕜] {m r : ℕ}
    (e : Fin m ↪ Fin r) {g : Langlands.GeneralLinear m 𝕜}
    (hg : g ∈ unitaryCompact 𝕜 m) : glCoordinateEmbedding e g ∈ unitaryCompact 𝕜 r := by
  have hstar (A : Matrix (Fin m) (Fin m) 𝕜) :
      star (coordinateMatrixEmbedding e A) = coordinateMatrixEmbedding e (star A) := by
    change ((Matrix.fromBlocks A 0 0 1).reindex (coordinateSumEquiv e) (coordinateSumEquiv e))ᴴ =
      (Matrix.fromBlocks Aᴴ 0 0 1).reindex (coordinateSumEquiv e) (coordinateSumEquiv e)
    rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, Matrix.conjTranspose_one]
  rw [mem_unitaryCompact_iff] at hg ⊢
  change star (coordinateMatrixEmbedding e g.val) * coordinateMatrixEmbedding e g.val = 1
  rw [hstar, ← map_mul, hg, map_one]

private theorem chartSign_mem_unitaryCompact : chartSign ∈ unitaryCompact ℂ 2 := by
  change chartSign.val ∈ Matrix.unitaryGroup (Fin 2) ℂ
  rw [chartSign, Langlands.GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_mem_unitary,
    Pi.mem_unitary_iff]
  intro i
  fin_cases i <;> simp [Unitary.mem_iff]

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
  (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin r)

local notation "P" => ArchimedeanPlaceModel.ofIsComplex w.property
local notation "hij" => e.injective.ne (zero_ne_one : (0 : Fin 2) ≠ 1)

/-- The signed unitary chart is supported in the standard adelic compact subgroup. -/
theorem complexPlaceSignedPolarCompact_mem_standardCompact (x : ℝ × ℝ) :
    AdelicGL.ofInfinite K r ((archimedeanGLCoordinates K r).symm
      (complexPlaceSignedPolarCompact w e x)) ∈ standardCompact K r := by
  unfold complexPlaceSignedPolarCompact complexPlacePolarCompact
  rw [map_mul, map_mul]
  change (ArchimedeanPlaceModel.ofIsComplex w.property).inclusion r
    (glCoordinateEmbedding e chartSign) *
      (ArchimedeanPlaceModel.ofIsComplex w.property).inclusion r
        (glCoordinateEmbedding e (Unitary.toUnits (polarCompact x))) ∈ standardCompact K r
  exact (standardCompact K r).mul_mem
    (ArchimedeanPlaceModel.inclusion_mem_standardCompact P
      (glCoordinateEmbedding_mem_unitaryCompact e chartSign_mem_unitaryCompact))
    (ArchimedeanPlaceModel.inclusion_mem_standardCompact P
      (glCoordinateEmbedding_mem_unitaryCompact e (polarCompact x).property))

variable {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c

/-- The flat complex-place root kernel with a prescribed lift of the Weyl element. -/
def kpComplexRankOneKernel (W : E) (φ : E → ℂ) (g : E) (ν : Fin r → ℂ) (z : ℂ) : ℂ :=
  flatBorelFamily p φ ν (W * kpAdelicTransvectionLift D hij (ArchimedeanPlaceModel.rootAdele P z) * g)

/-- The complex rank-one parameter for the polar Mellin normalization. -/
def kpComplexRankOneParameter (β : ℂ) (ν : Fin r → ℂ) : ℂ :=
  -kpPlaceCorootExponent P (e 1) (e 0) β ν / 2 - 1

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]

private theorem exists_lift_eq_kpAdelicTransvectionLift
    (hA : ∀ a : A, a ^ n = 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology) {i j : Fin r} (h : i < j)
    (t : Adeles K) :
    letI := D.adelicTopology
    ∃ (a b : ℕ) (hab : a + b = r) (x : AdelicBlockUnipotent K a b),
      kpAdelicTransvectionLift D h.ne t = U.lift hab x := by
  let _ := D.adelicTopology
  let a := (i : ℕ) + 1
  let b := r - a
  have hab : a + b = r := by dsimp [a, b]; omega
  let i' : Fin a := ⟨i, by dsimp [a]; omega⟩
  let j' : Fin b := ⟨j - a, by dsimp [b, a]; omega⟩
  let f := finSumFinEquiv.trans (finCongr hab)
  have hi : f (Sum.inl i') = i := Fin.ext rfl
  have hj : f (Sum.inr j') = j := by
    apply Fin.ext
    change a + ((j : ℕ) - a) = j
    dsimp [a]
    omega
  let d := algebraMap K (Adeles K) ((n : K)⁻¹) * t
  let X : Matrix (Fin a) (Fin b) (Adeles K) := Matrix.single i' j' d
  have hX : blockUnipotent hab X = transvectionUnit h.ne d := by
    apply Units.ext
    rw [coe_transvectionUnit, ← hi, ← hj]
    ext k l
    obtain ⟨k', rfl⟩ := f.surjective k
    obtain ⟨l', rfl⟩ := f.surjective l
    simp only [blockUnipotent_val, Matrix.reindex_apply, Matrix.submatrix_apply,
      show (finSumFinEquiv.trans (finCongr hab)) = f from rfl, Equiv.symm_apply_apply,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq]
    rcases k' with k | k <;> rcases l' with l | l <;>
      simp [X, Matrix.one_apply, Matrix.single_apply]
  refine ⟨a, b, hab, Multiplicative.ofAdd X ^ n, ?_⟩
  have hp := U.isUnipotentLift hab X
  rw [hX] at hp
  change kpAdelicPowerOfLift D (transvectionUnit h.ne d) = _
  rw [← hp, kpAdelicPowerOfLift_eq D hA, map_pow]

private theorem kpFlatInducedLaw {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology) {χ : M →* ℂˣ} {φ : E → ℂ}
    (hφ : letI := D.adelicTopology; IsBorelInducedLaw p U M hM χ φ) (ν : Fin r → ℂ) :
    letI := D.adelicTopology
    IsBorelInducedLaw p U M hM (kpEisensteinTwist D c ν χ) (flatBorelFamily p φ ν) := by
  let _ := D.adelicTopology
  let hT := kpPowerCenterPreimage_le_borelTorusPreimage D c
  have h := isBorelInducedLaw_of_isFlatBorelFamily U hM hT hφ
    (isFlatBorelFamily_flatBorelFamily p φ) ν
  have hχ : χ * borelTorusTwist hT ν = kpEisensteinTwist D c ν χ := by
    ext m
    rw [MonoidHom.mul_apply, Units.val_mul,
      borelTorusTwist_apply hT ν (kpPowerCenterCoordinates_spec D c m).symm, kpEisensteinTwist_apply]
  rwa [hχ] at h

variable [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- The flat root kernel at a complex place is continuous in the root coordinate. -/
theorem continuous_kpComplexRankOneKernel (hA : ∀ a : A, a ^ n = 1) (W : E) {φ : E → ℂ}
    (hφ : letI := D.adelicTopology; Continuous φ) (g : E) (ν : Fin r → ℂ) :
    Continuous (kpComplexRankOneKernel w e D W φ g ν) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  have hp : Continuous p := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hF : Continuous (flatBorelFamily p φ ν) :=
    continuous_flatBorelFamily_apply hp hφ ν
  have hRoot : Continuous (kpAdelicTransvectionLift D hij) :=
    continuous_kpAdelicTransvectionLift D hOpen hπ hA hij
  have hU : Continuous (fun z : ℂ =>
      kpAdelicTransvectionLift D hij (ArchimedeanPlaceModel.rootAdele P z)) :=
    hRoot.comp (ArchimedeanPlaceModel.continuous_rootAdele P)
  have hEval : Continuous (fun z : ℂ =>
      W * kpAdelicTransvectionLift D hij (ArchimedeanPlaceModel.rootAdele P z) * g) :=
    (continuous_const.mul hU).mul_const g
  exact hF.comp hEval

include hOpen hπ in
/-- A lift of the signed compact chart determines the polar amplitude of every flat
family with the given inducing character, at evaluation points over the standard compact. -/
theorem exists_kpComplexRankOnePolarAmplitude
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = complexPlaceRankOne w e complexGLTwoWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D P c (Ne.symm hij) x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ L : C(ℝ × ℝ, E),
      (∀ x, p (L x) = AdelicGL.ofInfinite K r ((archimedeanGLCoordinates K r).symm
        (complexPlaceSignedPolarCompact w e x))) ∧
      ∀ {φ : E → ℂ}, IsBorelInducedLaw p U M hM χ φ →
        ∀ {g : E}, p g ∈ standardCompact K r → ∀ ν : Fin r → ℂ,
          HasPolarAmplitude (kpComplexRankOneKernel w e D W φ g ν) (fun x => φ (L x * g))
            (kpComplexRankOneParameter w e β ν) := by
  let _ := D.adelicTopology
  obtain ⟨L, hL, hI⟩ := exists_kpComplexPolarIwasawaLift D hOpen hπ hA c w e W hW
  refine ⟨L, hL, fun {φ} hφ {g} hg ν s hs θ _ => ?_⟩
  let z := Complex.polarCoord.symm (s, θ)
  let N := kpAdelicTransvectionLift D hij (ArchimedeanPlaceModel.rootAdele P (starRingEnd ℂ z))
  let m := kpPlacePositiveCoroot D P c (Ne.symm hij) ⟨chartRadius z, chartRadius_pos z⟩
  let k := L (radialParameter s, θ) * g
  let F := flatBorelFamily p φ ν
  have hF : IsBorelInducedLaw p U M hM (kpEisensteinTwist D c ν χ) F :=
    kpFlatInducedLaw D c U hφ ν
  have hN : F (N * k) = F k := by
    obtain ⟨a, b, hab, x, hx⟩ := exists_lift_eq_kpAdelicTransvectionLift D hA U h01
      (ArchimedeanPlaceModel.rootAdele P (starRingEnd ℂ z))
    change kpAdelicTransvectionLift D hij _ = U.lift hab x at hx
    change F (kpAdelicTransvectionLift D hij _ * k) = F k
    rw [hx]
    exact hF.2 hab x k
  have hk : p k ∈ standardCompact K r := by
    change p (L (radialParameter s, θ) * g) ∈ standardCompact K r
    rw [map_mul, hL]
    exact (standardCompact K r).mul_mem (complexPlaceSignedPolarCompact_mem_standardCompact w e _) hg
  have hflat : F k = φ k := by
    change flatBorelFamily p φ ν k = φ k
    rw [flatBorelFamily_eq_borelIwasawaHeightCharacter,
      borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν hk, one_mul]
  have hweight := kpPlacePositiveCoroot_twist_mul_halfModulus P (Ne.symm hij) D c χ β hβ ν
    ⟨chartRadius z, chartRadius_pos z⟩
  have hz : ‖z‖ = s := (Complex.norm_polarCoord_symm (s, θ)).trans (abs_of_pos hs)
  change F (W * kpAdelicTransvectionLift D hij (ArchimedeanPlaceModel.rootAdele P z) * g) =
    ((1 + s ^ 2 : ℝ) : ℂ) ^ (-kpComplexRankOneParameter w e β ν - 1) • φ k
  rw [hI s θ hs, mul_assoc (m : E), mul_assoc N]
  change F (↑m * (N * k)) = _
  rw [hF.1 m (N * k), hN, hflat, hweight, smul_eq_mul]
  apply congrArg (· * φ k)
  change ((chartRadius z : ℝ) : ℂ) ^ kpPlaceCorootExponent P (e 1) (e 0) β ν = _
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [chartRadius, chartNormSq, hz,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log (Real.sqrt_nonneg _), ← Complex.ofReal_log hpos.le,
    Real.log_sqrt hpos.le, Complex.ofReal_div, Complex.ofReal_ofNat, kpComplexRankOneParameter]
  congr 1
  ring

include hOpen hπ in
/-- The lifted complex chart gives a holomorphic numerator for the rank-one integral
at points over the standard compact subgroup. -/
theorem exists_kpComplexRankOneNumerators
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = complexPlaceRankOne w e complexGLTwoWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D P c (Ne.symm hij) x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ L : C(ℝ × ℝ, E),
      (∀ x, p (L x) = AdelicGL.ofInfinite K r ((archimedeanGLCoordinates K r).symm
        (complexPlaceSignedPolarCompact w e x))) ∧
      ∀ {φ : E → ℂ}, Continuous φ → IsArchimedeanSmooth p φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ {g : E}, p g ∈ standardCompact K r → ∀ N : ℕ,
          let u := kpComplexRankOneParameter w e β
          let B := fun x => φ (L x * g)
          DifferentiableOn ℂ (fun ν => polarAmplitudeNumerator N B (u ν))
            {ν | -((N + 1 : ℕ) : ℝ) < (2 * u ν).re} ∧
          ∀ ν, 0 < (u ν).re →
            polarAmplitudeNumerator N B (u ν) = denominator (N + 1) (2 * u ν) •
              (∫ z, kpComplexRankOneKernel w e D W φ g ν z) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  obtain ⟨L, hL, hAmp⟩ := exists_kpComplexRankOnePolarAmplitude w e D c hOpen hπ hA h01 U W hW χ β hβ
  refine ⟨L, hL, fun {φ} hφ hSmooth hLaw {g} hg N => ?_⟩
  dsimp only
  have hB : Continuous (fun x => φ (L x * g)) := hφ.comp (L.continuous.mul_const g)
  have hBSmooth : ContDiffOn ℝ ∞ (fun x => φ (L x * g)) (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    have h := contDiffOn_complexPlacePolarLift_amplitude w e L hL hSmooth (1 : E) g
    simp only [one_mul] at h
    exact h
  have hu : Differentiable ℂ (kpComplexRankOneParameter w e β) := by
    unfold kpComplexRankOneParameter kpPlaceCorootExponent
    fun_prop
  refine ⟨(differentiableOn_polarAmplitudeNumerator N hB hBSmooth).comp hu.differentiableOn
    (fun _ hν => hν), fun ν hν => ?_⟩
  exact (hAmp hLaw hg ν).numerator_eq_smul_integral N
    (continuous_kpComplexRankOneKernel w e D hOpen hπ hA W hφ g ν) hB hBSmooth hν

end Langlands.KazhdanPatterson
