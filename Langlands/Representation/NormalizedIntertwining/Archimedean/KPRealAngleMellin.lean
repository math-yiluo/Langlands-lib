import Langlands.Representation.NormalizedIntertwining.Archimedean.KPComplexPolarMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPRealAngleIwasawa
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCotangentMellin

/-! # The real-place Kazhdan–Patterson intertwining integral in the angle coordinate -/

noncomputable section

open Filter MeasureTheory NumberField Set
open scoped Classical ContDiff Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean.RealSwapLandingRankOne (cotan)
open Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear (blockUnipotent blockUnipotent_val)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (standardCompact)
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open Langlands.TruncatedMellin (denominator)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c

section Induction

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]

/-- In the induced model, a canonical positive-root lift acts trivially on the left.
    The root is realized in the unipotent radical of a standard block parabolic. -/
theorem kpAdelicTransvectionLift_invariant_of_inducedLaw
    (hA : ∀ a : A, a ^ n = 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology) {χ : M →* ℂˣ} {φ : E → ℂ}
    (hφ : letI := D.adelicTopology; IsBorelInducedLaw p U M hM χ φ)
    {i j : Fin r} (h : i < j) (t : Adeles K) (g : E) :
    φ (kpAdelicTransvectionLift D h.ne t * g) = φ g := by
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
  have hr : kpAdelicTransvectionLift D h.ne t = U.lift hab (Multiplicative.ofAdd X ^ n) := by
    have hp := U.isUnipotentLift hab X
    rw [hX] at hp
    change kpAdelicPowerOfLift D (transvectionUnit h.ne d) = _
    rw [← hp, kpAdelicPowerOfLift_eq D hA, map_pow]
  rw [hr]
  exact hφ.2 hab _ g

/-- Flat deformation twists the inducing character by the Kazhdan–Patterson
    parameter character. -/
theorem isBorelInducedLaw_kpEisensteinTwist {σ : RationalGL K r →* E}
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

end Induction

variable (w : {w : NumberField.InfinitePlace K // w.IsReal}) (e : Fin 2 ↪ Fin r)

local notation "P" => ArchimedeanPlaceModel.ofIsReal w.property
local notation "hij" => e.injective.ne (zero_ne_one : (0 : Fin 2) ≠ 1)

/-- The signed rotation at a real place belongs to the standard adelic compact subgroup. -/
theorem realPlaceAngleCompact_mem_standardCompact (θ : ℝ) :
    realPlaceRankOne w e (angleCompact θ) ∈ standardCompact K r :=
  (P).inclusion_mem_standardCompact
    (glCoordinateEmbedding_mem_unitaryCompact e (angleCompact_mem_unitaryCompact θ))

/-- The flat real-place root kernel with a prescribed lift of the Weyl element. -/
def kpRealRankOneKernel (W : E) (φ : E → ℂ) (g : E) (ν : Fin r → ℂ) (x : ℝ) : ℂ :=
  flatBorelFamily p φ ν (W * kpAdelicTransvectionLift D hij ((P).rootAdele x) * g)

/-- The real rank-one parameter for the cotangent Mellin normalization. -/
def kpRealRankOneParameter (β : ℂ) (ν : Fin r → ℂ) : ℂ :=
  -kpPlaceCorootExponent P (e 1) (e 0) β ν - 1

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- The lifted signed rotation is the cotangent amplitude for a flat kernel at a
    point over the standard compact subgroup. -/
theorem exists_kpRealRankOneCotangentAmplitude
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = realPlaceRankOne w e angleWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D P c (Ne.symm hij) x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ L : C(ℝ, E),
      (∀ θ, p (L θ) = realPlaceRankOne w e (angleCompact θ)) ∧
      ∀ {φ : E → ℂ}, IsBorelInducedLaw p U M hM χ φ →
        ∀ {g : E}, p g ∈ standardCompact K r → ∀ ν : Fin r → ℂ,
          HasCotangentAmplitude (kpRealRankOneKernel D w e W φ g ν) (fun θ => φ (L θ * g))
            (kpRealRankOneParameter w e β ν) := by
  let _ := D.adelicTopology
  obtain ⟨L, hL, hI⟩ := exists_kpRealAngleIwasawaLift D w e hOpen hπ hA c W hW
  refine ⟨L, hL, fun {φ} hφ {g} hg ν θ hθ => ?_⟩
  let x := realAngleRadius ⟨θ, hθ⟩
  let N := kpAdelicTransvectionLift D hij ((P).rootAdele (cotan θ))
  let m := kpPlacePositiveCoroot D P c (Ne.symm hij) x
  let k := L θ * g
  let F := flatBorelFamily p φ ν
  have hF : IsBorelInducedLaw p U M hM (kpEisensteinTwist D c ν χ) F :=
    isBorelInducedLaw_kpEisensteinTwist D c U hφ ν
  have hN : F (N * k) = F k :=
    kpAdelicTransvectionLift_invariant_of_inducedLaw D c hA U hF h01 ((P).rootAdele (cotan θ)) k
  have hk : p k ∈ standardCompact K r := by
    change p (L θ * g) ∈ standardCompact K r
    rw [map_mul, hL]
    exact (standardCompact K r).mul_mem (realPlaceAngleCompact_mem_standardCompact w e θ) hg
  have hflat : F k = φ k := by
    change flatBorelFamily p φ ν k = φ k
    rw [flatBorelFamily_eq_borelIwasawaHeightCharacter,
      borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν hk, one_mul]
  have hweight := kpPlacePositiveCoroot_twist_mul_halfModulus P (Ne.symm hij) D c χ β hβ ν x
  have hfactor : W * N = (m : E) * (N * L θ) := hI ⟨θ, hθ⟩
  change F (W * N * g) = (Real.sin θ : ℂ) ^ (kpRealRankOneParameter w e β ν + 1) • φ k
  rw [hfactor, mul_assoc (m : E), mul_assoc N]
  change F (↑m * (N * k)) = _
  rw [hF.1 m (N * k), hN, hflat, hweight, smul_eq_mul]
  apply congrArg (· * φ k)
  change (((Real.sin θ)⁻¹ : ℝ) : ℂ) ^ kpPlaceCorootExponent P (e 1) (e 0) β ν = _
  rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (Real.sin_pos_of_mem_Ioo hθ).le,
    ← Complex.cpow_neg, kpRealRankOneParameter, sub_add_cancel]

include hOpen hπ in
/-- The lifted real chart gives a holomorphic numerator for the real-place integral
    at every point over the standard compact subgroup. -/
theorem exists_kpRealRankOneNumerators
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = realPlaceRankOne w e angleWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D P c (Ne.symm hij) x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ L : C(ℝ, E),
      (∀ θ, p (L θ) = realPlaceRankOne w e (angleCompact θ)) ∧
      ∀ {φ : E → ℂ}, IsArchimedeanSmooth p φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ {g : E}, p g ∈ standardCompact K r → ∀ N : ℕ,
          let u := kpRealRankOneParameter w e β
          let B := fun θ => φ (L θ * g)
          DifferentiableOn ℂ (fun ν => angleNumerator N B (u ν))
            {ν | -((N + 1 : ℕ) : ℝ) < (u ν).re} ∧
          ∀ ν, 0 < (u ν).re →
            Integrable (kpRealRankOneKernel D w e W φ g ν) ∧
            angleNumerator N B (u ν) = denominator (N + 1) (u ν) •
              (∫ x, kpRealRankOneKernel D w e W φ g ν x) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  obtain ⟨L, hL, hAmp⟩ := exists_kpRealRankOneCotangentAmplitude D c w e hOpen hπ hA h01 U W hW χ β hβ
  refine ⟨L, hL, fun {φ} hSmooth hLaw {g} hg N => ?_⟩
  dsimp only
  have hB := contDiff_kpRealAngleLift_amplitude D w e L hL hSmooth g
  have hBN : ContDiff ℝ (N + 1) (fun θ => φ (L θ * g)) := hB.of_le (by simp)
  have hu : Differentiable ℂ (kpRealRankOneParameter w e β) := by
    unfold kpRealRankOneParameter kpPlaceCorootExponent
    fun_prop
  refine ⟨(differentiableOn_angleNumerator N hBN).comp hu.differentiableOn
    (fun _ hν => hν), fun ν hν => ?_⟩
  exact ⟨(hAmp hLaw hg ν).integrable hB.continuous hν,
    (hAmp hLaw hg ν).numerator_eq_smul_integral N hBN hν⟩

end Langlands.KazhdanPatterson
