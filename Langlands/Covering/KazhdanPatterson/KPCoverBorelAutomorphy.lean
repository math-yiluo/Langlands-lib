import Langlands.Covering.GeneralLinearCoverRegularity
import Langlands.Covering.KazhdanPatterson.KPCoverBorelInvariance
import Langlands.Covering.KazhdanPatterson.KPEisensteinCenterFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinSectionMajorant
import Langlands.Global.AdelicGLIwasawaHeightBound
import Langlands.Global.AdelicRepresentationHeightDominationProof

/-! # Automorphy of compact-finite Kazhdan–Patterson inducing sections -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter Topology NumberField
open Langlands.Global Langlands.Global.RepresentationGrowth
open Langlands.Global.PrimitiveAdelicHeight Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "G" => kpLinearScheme K r
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

@[simp]
theorem generalLinearMatrixProjection_kpCoverProjection :
    generalLinearMatrixProjection (F := K) (r := r) (kpCoverProjection D) = p := by
  apply MonoidHom.ext
  intro x
  exact (GeneralLinearGroupPoints.adelicEquiv K r).apply_symm_apply (p x)

variable (σ : RationalGL K r →* D.cocycle.Extension) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)

/-- The submodule of inducing sections finite under the preimage of the standard
archimedean compact subgroup. -/
def kpArchimedeanFiniteEisensteinSections (ω : kpPowerCenterPreimage D c →* ℂˣ) :
    Submodule ℂ (E → ℂ) :=
  kpEisensteinSections D c σ hOpen hπ hpowers hσ ω ⊓
    (FiniteVectors.subrepresentation
      ((Whittaker.rightTranslation ℂ E).comp (infiniteCompactPreimage p).subtype)).toSubmodule

variable {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}

theorem mem_kpArchimedeanFiniteEisensteinSections :
    f ∈ kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ ω ↔
      f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω ∧
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f := by
  change (f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω ∧
    IsInfiniteCompactFinite p f) ↔ _
  rw [kpArchimedeanCompact, isInfiniteSubgroupFinite_generalLinear_iff,
    generalLinearMatrixProjection_kpCoverProjection]

variable {N : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  {ε : A →* ℂˣ} {l : Fin r → ℝ}

include hN hrho in
/-- The spherical majorant gives moderate growth for the source norm of any positive-rank
closed matrix representation. -/
theorem kpEisensteinSection_hasCoverModerateGrowth
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω) :
    Langlands.Covering.CentralCover.HasModerateGrowth rho (kpCoverProjection D) f := by
  let W := iwasawaWeight K r (fun i => l i + borelRho r i)
  have hW : 0 < W 1 := iwasawaWeight_pos K r _ _
  obtain ⟨M, hM, hfW⟩ :=
    kpEisensteinSection_exists_norm_le_iwasawaWeight D hpowers hOpen hπ c σ hσ hω hl hf
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨M * W 1, mul_pos hM hW, 0, fun x => ?_⟩
    have hx : kpNumberFieldAdelicProjection D x = 1 := Subsingleton.elim _ _
    simpa only [hx, Real.rpow_zero, mul_one] using hfW x
  · obtain ⟨d, C, hC, hbound⟩ := exists_iwasawaWeight_mul_le_height_pow K r
      (fun i => l i + borelRho r i)
    let std := MatrixRepresentation.standard (Fin r) (CommRingCat.of K)
    obtain ⟨B, hB, e, hdom⟩ :=
      closedImmersionAdelicHeightDomination K G N r rho std hN hr hrho
    let scale : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace K, v.mult)
    have hscale : 0 < scale := pow_pos (by exact_mod_cast hN) _
    let B₀ := B * scale ^ e
    have hB₀ : 0 < B₀ := mul_pos (zero_lt_one.trans_le hB) (pow_pos hscale e)
    let norm (x : E) := adelicSourceNorm K G rho (kpCoverProjection D x)
    refine ⟨M * (C * W 1) * B₀ ^ d, mul_pos (mul_pos hM (mul_pos hC hW)) (pow_pos hB₀ d),
      (e * d : ℕ), fun x => ?_⟩
    have hstd : AdelicMatrixHeight.height K r (p x) =
        adelicHeight K G std (kpCoverProjection D x) := by
      rw [← generalLinearMatrixProjection_kpCoverProjection D]
      exact (adelicHeight_standard K r (kpCoverProjection D x)).symm
    have hheight : AdelicMatrixHeight.height K r (p x) ≤ B₀ * norm x ^ e := calc
      _ = adelicHeight K G std (kpCoverProjection D x) := hstd
      _ ≤ B * adelicHeight K G rho (kpCoverProjection D x) ^ e := hdom _
      _ = B₀ * norm x ^ e := by
        simp only [adelicHeight_eq_scalar_mul_sourceNorm, mul_pow, B₀, norm, scale, mul_assoc]
    have hWheight : W (p x) ≤ C * W 1 * AdelicMatrixHeight.height K r (p x) ^ d := by
      simpa only [one_mul] using hbound 1 (p x)
    calc
      ‖f x‖ ≤ M * W (p x) := hfW x
      _ ≤ M * (C * W 1 * AdelicMatrixHeight.height K r (p x) ^ d) :=
        mul_le_mul_of_nonneg_left hWheight hM.le
      _ ≤ M * (C * W 1 * (B₀ * norm x ^ e) ^ d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ((AdelicMatrixHeight.one_le_height K r hr _).trans'
            zero_le_one) hheight d) (mul_nonneg hC.le hW.le)) hM.le
      _ = M * (C * W 1) * B₀ ^ d * norm x ^ ((e * d : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, mul_pow, ← pow_mul]
        ring

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

include hN hrho in
/-- The archimedean compact-finite inducing sections are automorphic on the quotient by the
adelic unipotent radical and rational Levi of the standard Borel, lifted to the cover. -/
theorem isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hf : f ∈ kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ ω) :
    letI := D.adelicTopology
    IsCoverAutomorphicFunctionOn hsmooth hcalc (kpCoverProjection D)
      (kpStandardBorelCoverSubgroup D σ hpowers) (kpArchimedeanCompact K r) rho f := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hf, hk⟩ := (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ).mp hf
  obtain ⟨hc, hs, hlev, _⟩ := (mem_borelInducedFunctions p
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) _ _ ω f).mp
      (Submodule.mem_inf.mp hf).1
  refine ⟨isLeftInvariantUnder_kpStandardBorelCoverSubgroup D σ hpowers hOpen hπ hσ hf,
    isSmoothFunction_of_generalLinear (kpCoverProjection D) hc ?_ ?_, hk, ?_,
    kpEisensteinSection_hasCoverModerateGrowth D σ c hOpen hπ hpowers hσ rho hN hrho hω hl hf⟩
  · simpa only [generalLinearMatrixProjection_kpCoverProjection] using hs
  · simpa only [generalLinearMatrixProjection_kpCoverProjection] using hlev
  · apply isCenterFinite_of_generalLinear (kpCoverProjection D) hsmooth hcalc
    · simpa only [generalLinearMatrixProjection_kpCoverProjection] using
        kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ
    · simpa only [generalLinearMatrixProjection_kpCoverProjection] using hs
    · simpa only [generalLinearMatrixProjection_kpCoverProjection] using
        kpEisensteinSection_isCenterFinite D σ c hOpen hπ hpowers hσ ω hf

end Langlands.KazhdanPatterson
