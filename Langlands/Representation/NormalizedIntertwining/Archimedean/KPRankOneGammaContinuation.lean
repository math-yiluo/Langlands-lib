import Langlands.Analysis.Meromorphic.GammaRegularizedMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPRealAngleMellin

/-! # Gamma regularization of the archimedean Kazhdan–Patterson rank-one integral -/

noncomputable section

open Filter MeasureTheory NumberField Set
open scoped Classical

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean (complexGLTwoWeyl)
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (standardCompact)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open Langlands.TruncatedMellin (gammaRegularizedMellin)
open NormalizedTwoCocycle.Extension (projection)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c

/-- At a real place, the rank-one integral converges absolutely for `0 < re u`, and
its value multiplied by `1 / Γ(u)` agrees there with an entire function of the flat parameter. -/
def KPRealRankOneGammaContinuationStatement : Prop :=
  have := ‹∀ v, IsTopologicalGroup (D.localCocycle v).Extension›;
  ∀ (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (w : {w : NumberField.InfinitePlace K // w.IsReal})
    (e : Fin 2 ↪ Fin r) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = realPlaceRankOne w e angleWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D
      (ArchimedeanPlaceModel.ofIsReal w.property) c h01.ne.symm x) : ℂ) = ((x : ℝ) : ℂ) ^ β),
    letI := D.adelicTopology
    ∀ {φ : E → ℂ}, IsArchimedeanSmooth p φ → IsBorelInducedLaw p U M hM χ φ →
      ∀ {g : E}, p g ∈ standardCompact K r →
        ∃ H : (Fin r → ℂ) → ℂ, Differentiable ℂ H ∧
          ∀ ν, 0 < (kpRealRankOneParameter w e β ν).re →
            Integrable (kpRealRankOneKernel D w e W φ g ν) ∧
            H ν = (Complex.Gamma (kpRealRankOneParameter w e β ν))⁻¹ *
              (∫ x, kpRealRankOneKernel D w e W φ g ν x)

theorem kpRealRankOneGammaContinuation : KPRealRankOneGammaContinuationStatement D c := by
  intro hOpen hπ hA w e h01 σ U W hW χ β hβ
  let _ := D.adelicTopology
  intro φ hSmooth hLaw g hg
  obtain ⟨lift, _, hNumerators⟩ :=
    exists_kpRealRankOneNumerators D c w e hOpen hπ hA h01 U W hW χ β hβ
  let u := kpRealRankOneParameter w e β
  let L : (Fin r → ℂ) →L[ℂ] ℂ :=
    ((ArchimedeanPlaceModel.ofIsReal w.property).place.mult : ℂ) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) (e 0) -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) (e 1))
  have hu (ν : Fin r → ℂ) : L ν + u 0 = u ν := by
    simp only [u, kpRealRankOneParameter, kpPlaceCorootExponent, L, Pi.zero_apply,
      smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  let F (N : ℕ) (ν : Fin r → ℂ) := angleNumerator N (fun θ => φ (lift θ * g)) (u ν)
  have hF (N : ℕ) := hNumerators hSmooth hLaw hg N
  obtain ⟨H, hH, hAgree⟩ := gammaRegularizedMellin (Fin r → ℂ) L (u 0)
    (fun ν => ∫ x, kpRealRankOneKernel D w e W φ g ν x) F
    (fun N => by simpa only [hu] using (hF N).1)
    (fun N ν hν => by
      simpa only [hu, smul_eq_mul] using ((hF N).2 ν (by simpa only [hu] using hν)).2)
  refine ⟨H, hH, fun ν hν => ⟨((hF 0).2 ν hν).1, ?_⟩⟩
  simpa only [hu] using hAgree ν (by simpa only [hu] using hν)

/-- At a complex place, the rank-one integral converges absolutely for `0 < re u`, and
its value multiplied by `1 / Γ(2u)` agrees there with an entire function of the flat parameter. -/
def KPComplexRankOneGammaContinuationStatement : Prop :=
  have := ‹∀ v, IsTopologicalGroup (D.localCocycle v).Extension›;
  ∀ (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (w : {w : NumberField.InfinitePlace K // w.IsComplex})
    (e : Fin 2 ↪ Fin r) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = complexPlaceRankOne w e complexGLTwoWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D
      (ArchimedeanPlaceModel.ofIsComplex w.property) c h01.ne.symm x) : ℂ) = ((x : ℝ) : ℂ) ^ β),
    letI := D.adelicTopology
    ∀ {φ : E → ℂ}, Continuous φ → IsArchimedeanSmooth p φ →
      IsBorelInducedLaw p U M hM χ φ → ∀ {g : E}, p g ∈ standardCompact K r →
        ∃ H : (Fin r → ℂ) → ℂ, Differentiable ℂ H ∧
          ∀ ν, 0 < (kpComplexRankOneParameter w e β ν).re →
            Integrable (kpComplexRankOneKernel w e D W φ g ν) ∧
            H ν = (Complex.Gamma (2 * kpComplexRankOneParameter w e β ν))⁻¹ *
              (∫ z, kpComplexRankOneKernel w e D W φ g ν z)

theorem kpComplexRankOneGammaContinuation : KPComplexRankOneGammaContinuationStatement D c := by
  intro hOpen hπ hA w e h01 σ U W hW χ β hβ
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  intro φ hφ hSmooth hLaw g hg
  obtain ⟨lift, _, hNumerators⟩ :=
    exists_kpComplexRankOneNumerators w e D c hOpen hπ hA h01 U W hW χ β hβ
  let u := kpComplexRankOneParameter w e β
  let L : (Fin r → ℂ) →L[ℂ] ℂ :=
    ((ArchimedeanPlaceModel.ofIsComplex w.property).place.mult : ℂ) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) (e 0) -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) (e 1))
  have hu (ν : Fin r → ℂ) : L ν + 2 * u 0 = 2 * u ν := by
    simp only [u, kpComplexRankOneParameter, kpPlaceCorootExponent, L, Pi.zero_apply,
      smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hPos (ν : Fin r → ℂ) : 0 < (L ν + 2 * u 0).re ↔ 0 < (u ν).re := by
    rw [hu]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact mul_pos_iff_of_pos_left (by norm_num)
  let F (N : ℕ) (ν : Fin r → ℂ) := polarAmplitudeNumerator N (fun x => φ (lift x * g)) (u ν)
  have hF (N : ℕ) := hNumerators hφ hSmooth hLaw hg N
  obtain ⟨H, hH, hAgree⟩ := gammaRegularizedMellin (Fin r → ℂ) L (2 * u 0)
    (fun ν => ∫ z, kpComplexRankOneKernel w e D W φ g ν z) F
    (fun N => by simpa only [hu] using (hF N).1)
    (fun N ν hν => by simpa only [hu, smul_eq_mul] using (hF N).2 ν ((hPos ν).1 hν))
  obtain ⟨amplitudeLift, _, hAmplitude⟩ :=
    exists_kpComplexRankOnePolarAmplitude w e D c hOpen hπ hA h01 U W hW χ β hβ
  have hB : Continuous (fun x => φ (amplitudeLift x * g)) :=
    hφ.comp (amplitudeLift.continuous.mul_const g)
  refine ⟨H, hH, fun ν hν => ⟨?_, ?_⟩⟩
  · exact (hAmplitude hLaw hg ν).integrable
      (continuous_kpComplexRankOneKernel w e D hOpen hπ hA W hφ g ν) hB hν
  · simpa only [hu] using hAgree ν ((hPos ν).2 hν)

/-- Both archimedean rank-one integral formulas admit entire Gamma regularizations. -/
def KPRankOneGammaContinuationStatement : Prop :=
  have := ‹∀ v, IsTopologicalGroup (D.localCocycle v).Extension›;
  KPRealRankOneGammaContinuationStatement D c ∧ KPComplexRankOneGammaContinuationStatement D c

theorem kpRankOneGammaContinuation : KPRankOneGammaContinuationStatement D c :=
  ⟨kpRealRankOneGammaContinuation D c, kpComplexRankOneGammaContinuation D c⟩

end Langlands.KazhdanPatterson
