import Langlands.Covering.KazhdanPatterson.KPHeightPeriodization
import Langlands.Covering.KazhdanPatterson.KPBlockConstantTermCuspidalStepInputs
import Langlands.Global.AdelicGLBorelBandCover
import Langlands.Global.LeftCosetCompactImageIntegrability

/-! # Height moments with bounded Borel logarithmic heights -/

noncomputable section

universe u w

open Filter MeasureTheory Set Topology
open Langlands.Global LeftCosetSpace Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open scoped ENNReal NNReal Pointwise

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open PrimitiveAdelicHeight

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

section Linear

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

@[simp] theorem blockLogHeight_singletons (g : AdelicGL K r) (i : Fin r) :
    blockLogHeight (BlockShape.singletons r) g i =
      Real.log ((iwasawaNorm K r i g : ℝ≥0) : ℝ) := by
  simp [blockLogHeight]
  exact congrArg (fun j => Real.log ((iwasawaNorm K r j g : ℝ≥0) : ℝ))
    (BlockShape.singletons_index i (0 : Fin 1))

/-- The diagonal norm band of radius `R` in logarithmic coordinates for the adelic Borel. -/
def borelLogBand (R : ℝ) : Set (AdelicGL K r) :=
  {g | ∀ i, |blockLogHeight (BlockShape.singletons r) g i| ≤ R}

/-- A logarithmic Borel band has compact representatives modulo the rational Borel. -/
theorem exists_isCompact_borelLogBand_representatives (R : ℝ) :
    ∃ C : Set (AdelicGL K r), IsCompact C ∧
      ∀ g ∈ borelLogBand R, ∃ δ ∈ (BlockShape.singletons r).parabolic K,
        AdelicGL.rational K r δ * g ∈ C := by
  obtain ⟨B, hB, hrep⟩ := exists_isCompact_borelBandCover K r
    (Real.exp (-R)) (Real.exp R) (Real.exp_pos _)
  let C := Subtype.val '' B * (standardCompact K r : Set (AdelicGL K r))
  refine ⟨C, (hB.image continuous_subtype_val).mul (isCompact_standardCompact K r), ?_⟩
  intro g hg
  obtain ⟨β, κ, hEq, hβ, hκ⟩ := exists_isStandardIwasawaFactorization K r g
  let b : upperTriangularSubgroup r (Adeles K) := ⟨β, hβ⟩
  let k : standardCompact K r := ⟨κ, hκ⟩
  change g = (b : AdelicGL K r) * (k : AdelicGL K r) at hEq
  have hband (i : Fin r) :
      Real.exp (-R) ≤ ((upperTriangularNorm K r i b : ℝ≥0) : ℝ) ∧
        ((upperTriangularNorm K r i b : ℝ≥0) : ℝ) ≤ Real.exp R := by
    have hi := hg i
    rw [blockLogHeight_singletons, hEq, iwasawaNorm_borel_mul_compact] at hi
    have hx : 0 < ((upperTriangularNorm K r i b : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (upperTriangularNorm K r i b).ne_zero)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hi
    exact ⟨(Real.le_log_iff_exp_le hx).mp hlo, (Real.log_le_iff_le_exp hx).mp hhi⟩
  obtain ⟨δ, hδ⟩ := hrep b hband
  refine ⟨δ.val, (BlockShape.singletons_mem_parabolic_iff K _).mpr δ.property, ?_⟩
  rw [hEq, ← mul_assoc]
  exact Set.mul_mem_mul ⟨rationalUpperTriangular K r δ * b, hδ, rfl⟩ k.property

end Linear

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ δ, kpNumberFieldAdelicProjection D (σ δ) = AdelicGL.rational K r δ)

local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "hCover" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

open scoped CategoryTheory.MonObj in
include hOpen hπ in
/-- Compact sets in the adelic matrix group have compact inverse images on the cover. -/
theorem isCompact_preimage_kpNumberFieldAdelicProjection {C : Set (AdelicGL K r)}
    (hC : IsCompact C) :
    letI := D.adelicTopology
    IsCompact (p ⁻¹' C) := by
  letI := D.adelicTopology
  haveI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  let e := GeneralLinearGroupPoints.adelicHomeomorph K r
  have heq : p ⁻¹' C = kpCoverProjection D ⁻¹' (e ⁻¹' C) := by
    ext x
    change p x ∈ C ↔ e (kpCoverProjection D x) ∈ C
    rw [kpCoverProjection_apply]
    change p x ∈ C ↔ e (e.symm (p x)) ∈ C
    rw [e.apply_symm_apply]
  rw [heq]
  exact (hCover).isProperMap.isCompact_preimage (e.toHomeomorph.isCompact_preimage.mpr hC)

include hOpen hπ hσ in
/-- A continuous parabolic-invariant function supported in one compact set modulo the
rational parabolic has finite moments of its nonnegative periodization. -/
theorem exists_kp_fundamentalDomain_height_moments_of_compact (P : BlockShape r) (f : E → ℂ) :
    letI := D.adelicTopology
    letI : MeasurableSpace E := borel _
    Continuous f →
    (∀ δ ∈ P.parabolic K, ∀ g, f (σ δ * g) = f g) →
    (∃ B : Set E, IsCompact B ∧ ∀ g, f g ≠ 0 → ∃ δ ∈ P.parabolic K, σ δ * g ∈ B) →
    ∀ (μ : Measure E) [μ.IsHaarMeasure],
    ∃ F : Set E, IsFundamentalDomain σ.range F μ ∧ ∀ N : ℕ,
      (∫⁻ g in F, ENNReal.ofReal (AdelicMatrixHeight.height K r (p g) ^ N) *
        ∑' c : RationalParabolicCosets K P, ‖f (σ (Quotient.out c) * g)‖ₑ ∂μ) < ∞ := by
  letI := D.adelicTopology
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  letI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  letI : SecondCountableTopology E := (hCover).secondCountableTopology
  letI : T2Space E := (hCover).t2Space
  intro hf hinv hcomp μ hμ
  obtain ⟨B, hB, hrep⟩ := hcomp
  apply exists_kp_fundamentalDomain_height_moments D hOpen hπ σ hσ P f hf hinv μ
  intro N
  let Λ := (P.parabolic K).map σ
  have hΓ := kpRationalRange_isDiscrete D hOpen hπ σ hσ
  have hΛ : Λ ≤ σ.range := Subgroup.map_le_range _ _
  have hdisc : IsDiscrete (Λ : Set E) := hΓ.mono hΛ
  let a := kpPeriodizationHeight D
  obtain ⟨M, hM⟩ := (hB.image (((continuous_kpPeriodizationHeight D hOpen hπ).pow N).mul
    hf.norm)).bddAbove
  have hM' (g : E) (hg : g ∈ B) : a g ^ N * ‖f g‖ ≤ M := hM ⟨g, hg, rfl⟩
  refine lintegral_lt_top_of_compact_image_bounds Λ hdisc μ (fun _ : Unit => B)
    (fun _ => hB) (fun _ => ENNReal.ofReal M) ?_ ?_
  · simpa [tsum_fintype] using
      ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M)) (hB.measure_lt_top (μ := μ))
  intro z hz
  have hne : f z.out ≠ 0 := by
    intro h
    apply hz
    simp [h]
  obtain ⟨δ, hδ, hδB⟩ := hrep z.out hne
  let l : Λ := ⟨σ δ, ⟨δ, hδ, rfl⟩⟩
  refine ⟨(), ⟨σ δ * z.out, hδB, (mk_subgroup_mul Λ l z.out).trans (mk_out Λ z)⟩, ?_⟩
  have horbit : orbitHeight σ.range a z.out ≤ a (σ δ * z.out) := by
    rw [← orbitHeight_mul_left σ.range a (⟨σ δ, ⟨δ, rfl⟩⟩ : σ.range) z.out]
    exact orbitHeight_le σ.range (fun _ => le_max_left _ _) _
  have hp := pow_le_pow_left₀
    (zero_le_one.trans (one_le_orbitHeight σ.range (fun _ => le_max_left _ _) z.out)) horbit N
  have ha (g : E) : 0 ≤ a g ^ N := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  calc
    ENNReal.ofReal (orbitHeight σ.range a z.out ^ N) * ‖f z.out‖ₑ ≤
        ENNReal.ofReal (a (σ δ * z.out) ^ N) * ‖f z.out‖ₑ :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hp) _
    _ ≤ ENNReal.ofReal M := by
      rw [← hinv δ hδ z.out, ← ofReal_norm, ← ENNReal.ofReal_mul (ha _)]
      exact ENNReal.ofReal_le_ofReal (hM' _ hδB)

include hOpen hπ hσ in
/-- A continuous rational-Borel-invariant function supported in a bounded Borel logarithmic
height band gives a periodization with every height moment on one fundamental domain. -/
theorem exists_kp_fundamentalDomain_height_moments_borelLogBand (f : E → ℂ) (R : ℝ) :
    letI := D.adelicTopology
    letI : MeasurableSpace E := borel _
    Continuous f →
    (∀ δ ∈ (BlockShape.singletons r).parabolic K, ∀ g, f (σ δ * g) = f g) →
    (∀ g, f g ≠ 0 → p g ∈ borelLogBand R) →
    ∀ (μ : Measure E) [μ.IsHaarMeasure],
    ∃ F : Set E, IsFundamentalDomain σ.range F μ ∧ ∀ N : ℕ,
      (∫⁻ g in F, ENNReal.ofReal (AdelicMatrixHeight.height K r (p g) ^ N) *
        ∑' c : RationalParabolicCosets K (BlockShape.singletons r),
          ‖f (σ (Quotient.out c) * g)‖ₑ ∂μ) < ∞ := by
  letI := D.adelicTopology
  letI : MeasurableSpace E := borel _
  intro hf hinv hband μ hμ
  apply exists_kp_fundamentalDomain_height_moments_of_compact D hOpen hπ σ hσ
    (BlockShape.singletons r) f hf hinv _ μ
  obtain ⟨C, hC, hrep⟩ := exists_isCompact_borelLogBand_representatives (K := K) (r := r) R
  refine ⟨p ⁻¹' C, isCompact_preimage_kpNumberFieldAdelicProjection D hOpen hπ hC, ?_⟩
  intro g hg
  obtain ⟨δ, hδ, hmem⟩ := hrep _ (hband g hg)
  exact ⟨δ, hδ, by simpa only [mem_preimage, map_mul, hσ] using hmem⟩

end Langlands.KazhdanPatterson
