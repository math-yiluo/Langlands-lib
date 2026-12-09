import Langlands.Covering.KazhdanPatterson.KPFixedLevelSectionSpace
import Langlands.Covering.KazhdanPatterson.KPEisensteinDerivativeSeriesBounds

/-!
# A common growth exponent for fixed-level inducing sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.InfiniteAdelicGroupPoints (plotSmoothEnvelopingAction)
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)

local notation "E" => D.cocycle.Extension
local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

/-- A matrix-height exponent that bounds the spherical weight of an inducing character
of real exponent `l`. -/
def kpSectionGrowthExponent (K : Type u) [Field K] [NumberField K] {r : ℕ}
    (l : Fin r → ℝ) : ℕ :=
  (exists_iwasawaWeight_mul_le_height_pow K r (fun i => l i + borelRho r i)).choose

include hω hl

/-- Every section of the inducing character has uniform moderate growth with the same
matrix-height exponent. The constants may depend on the section and the derivative. -/
theorem kpEisensteinSections_uniformModerateGrowth {f : E → ℂ} (hf : f ∈ 𝒮)
    (a : ArchimedeanGL.EnvelopingAlgebra K r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : E, ‖envelopingDerivative p a f e‖ ≤
      C * AdelicMatrixHeight.height K r (p e) ^ kpSectionGrowthExponent K l := by
  let s (i : Fin r) := l i + borelRho r i
  obtain ⟨M, hM, hweight⟩ := (exists_iwasawaWeight_mul_le_height_pow K r s).choose_spec
  obtain ⟨B, hB, hbound⟩ := kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ
    hω hl (kpEisensteinSections_envelopingDerivative D σ c hOpen hπ hA hσ a hf)
  refine ⟨B * (M * iwasawaWeight K r s 1),
    mul_nonneg hB.le (mul_nonneg hM.le (iwasawaWeight_pos K r s 1).le), fun e => ?_⟩
  calc
    _ ≤ B * iwasawaWeight K r s (p e) := hbound e
    _ ≤ B * (M * iwasawaWeight K r s 1 *
        AdelicMatrixHeight.height K r (p e) ^ kpSectionGrowthExponent K l) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [one_mul, kpSectionGrowthExponent, s] using hweight 1 (p e)) hB.le
    _ = _ := (mul_assoc _ _ _).symm

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

local notation "std" => GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)
local notation "k" => kpSectionGrowthExponent K l

/-- At positive rank, one growth exponent for the standard matrix representation suffices to
realize every right-level-invariant inducing section in the fixed-level model. -/
def kpFixedLevelSectionSpace.ofSection (hr : 0 < r) (hstd : GroupScheme.IsClosedSubgroup std)
    (L : Subgroup E) (f : E → ℂ) (hf : f ∈ 𝒮) (hfL : IsRightInvariantUnder L f) :
    kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω hsmooth hcalc std hr hstd (k : ℝ) L := by
  obtain ⟨hcont, hs, _, _, _⟩ := (mem_borelInducedFunctions p
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    (kpPowerCenterPreimage D c) (kpPowerCenterPreimage_le_borelPreimage D c) ω f).mp
    (Submodule.mem_inf.mp hf).1
  choose g hg using hs
  let h e := (GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv K r).symm (g e)
  let π₀ := linearSchemeProjection p
  have hgrowth' : HasUniformGrowthExponent hsmooth hcalc std π₀ (k : ℝ) f := by
    refine ⟨h, fun e => ?_, fun a => ?_⟩
    · apply (isArchimedeanSlice_linearSchemeProjection_iff p e (h e).val).mpr
      rw [show (fun x => (h e).val ((GeneralLinearGroupPoints.infiniteHomeomorph K r).symm x)) =
          (g e).val by
        change (GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv K r (h e)).val = _
        dsimp only [h]
        rw [LinearEquiv.apply_symm_apply]]
      exact hg e
    · let b := GeneralLinearGroupPoints.infiniteEnvelopingEquiv K r hsmooth hcalc a
      obtain ⟨C, -, hC⟩ :=
        kpEisensteinSections_uniformModerateGrowth D c hOpen hπ hA σ hσ hω hl hf b
      let scale : ℝ := (r : ℝ) ^ (∑ v : NumberField.InfinitePlace K, v.mult)
      refine ⟨C * scale ^ k, fun e => ?_⟩
      have hderiv := congrArg (fun x : ArchimedeanGL.SmoothFunctions K r => x.val 1)
        (GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv_envelopingAction K r hsmooth
          hcalc a (h e))
      rw [GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv_apply, map_one] at hderiv
      change (plotSmoothEnvelopingAction K (kpLinearScheme K r) hsmooth hcalc a (h e)).val 1 =
        (ArchimedeanGL.envelopingAction K r b
          (GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv K r (h e))).val 1 at hderiv
      rw [hderiv]
      dsimp only [h]
      rw [LinearEquiv.apply_symm_apply,
        ← envelopingDerivative_eq_of_slice
          (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).isOpenMap b (hg e),
        Real.rpow_natCast, RepresentationGrowth.adelicSourceNorm_standard,
        adelicHomeomorph_linearSchemeProjection]
      simpa only [AdelicMatrixHeight.height_eq_scalar_mul_sourceNorm, ← mul_assoc, mul_pow, scale]
        using hC e
  let v : UniformGrowthFrechetSpace hsmooth hcalc std π₀ 1 hr hstd (k : ℝ) L :=
    ⟨f, fun x ⟨y, hy⟩ e => by
      have hx : x = 1 := hy.symm
      rw [hx, one_mul], hcont, hfL, hgrowth'⟩
  exact ⟨v, hf⟩

theorem kpFixedLevelSectionSpace.toLinearMap_ofSection
    (hr : 0 < r) (hstd : GroupScheme.IsClosedSubgroup std)
    (L : Subgroup E) (f : E → ℂ) (hf : f ∈ 𝒮) (hfL : IsRightInvariantUnder L f) :
    kpFixedLevelSectionSpace.toLinearMap D c hOpen hπ hA σ hσ ω
        hsmooth hcalc std hr hstd (k : ℝ) L
      (kpFixedLevelSectionSpace.ofSection D c hOpen hπ hA σ hσ hω hl
        hsmooth hcalc hr hstd L f hf hfL) = f :=
  rfl

end Langlands.KazhdanPatterson
