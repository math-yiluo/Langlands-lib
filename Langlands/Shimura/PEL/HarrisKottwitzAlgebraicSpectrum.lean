import Langlands.Automorphic.GroupSchemeCanonicalClassicalCuspidalClassBijectionProof
import Langlands.Analysis.HilbertSumTransport
import Langlands.Shimura.PEL.HarrisKottwitzFiniteLevelSpectrum
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalL2
import Langlands.Shimura.Unitary.SimilitudeNoProperParabolic

/-! # The algebraic spectrum of the Harris quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum

open KottwitzGlobal KottwitzReal Langlands.Analysis Langlands.Automorphic.GroupSchemeFunctions Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
  Langlands.GroupScheme Langlands.TraceFormula

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {hG : IsConnectedReductive D.rationalGroupScheme} (S : D.HarrisHilbertSpectrum C hG)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)
variable (hD : D.IsDivision)
  (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ) (hχ : Continuous χ)

local notation "ε" => inversePositiveScaleCharacter s χ
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Forms" => D.automorphicCharacterForms C z ε

/-- The automorphic forms from the inverse-scale realization of a Hilbert summand. -/
def formSummand (i : S.Index) : Submodule ℂ Forms :=
  LinearMap.range ((S.forms i).inverseScaleForms hD χ hχ)

private def cuspidalImage : Submodule ℂ L₂ :=
  (canonicalCuspidalFormL2Image ℚ G centralSplitTorusCharacter
    (S.maximalCompact.comap (ofInfinite ℚ G).toMonoidHom) S.matrix S.smooth
    (adelicDifferentialCommutator_of_smooth ℚ G S.smooth) parabolicDynamic hG
    S.matrix_closed S.isMaximalCompact.isMaximalCompact_comap_ofInfinite S.matrixDim_pos
    ).toSubmodule

variable [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]

set_option maxHeartbeats 150000 in
private theorem scaleTwist_mem_cuspidalImage (φ : Forms) :
    (D.automorphicScaleTwistToL2 C χ hD hG hχ : Forms →ₗ[ℂ] L₂) φ ∈ cuspidalImage S := by
  let ψ := D.automorphicAdelicScaleTwist C χ hχ φ.val
  have hψ (r : positiveRealScalars) (p : D.AdelicPoints) :
      ψ.val (p.1 * (z r).val, p.2) = ψ.val p := by
    change D.automorphicScaleTwist C χ φ (p.1 * scalarPoint s r.val, p.2) = _
    have hc := (Subgroup.mem_center_iff.mp (scalarCentral s r.val).property) p.1
    change p.1 * scalarPoint s r.val = scalarPoint s r.val * p.1 at hc
    rw [hc, ← one_mul p.2]
    exact D.automorphicScaleTwist_positiveScalar C χ φ r p
  let ψ₁ : D.automorphicCharacterForms C z 1 := ⟨ψ, fun r => by
    change D.automorphicKAction C (z r) ψ = ((1 : ℂˣ) : ℂ) • ψ
    simp only [Units.val_one, one_smul]
    apply Subtype.ext
    funext p
    rw [automorphicKAction_apply_coe]
    exact hψ r p⟩
  have hle : S.maximalCompact.comap (ofInfinite ℚ G).toMonoidHom ≤
      D.infiniteRealMaximalCompact C := by
    rw [S.compactAtInfinity]
    exact D.infiniteArchimedeanCompact_le_infiniteRealMaximalCompact C
  let hcalc := adelicDifferentialCommutator_of_smooth ℚ G S.smooth
  let hKinf := S.isMaximalCompact.isMaximalCompact_comap_ofInfinite
  let L := D.cuspidalL2Map C hD S.smooth hcalc S.matrix parabolicDynamic hG
    S.matrix_closed S.matrixDim_pos hKinf hle
  have he : D.automorphicScaleTwistToL2 C χ hD hG hχ φ = L ψ₁ := by
    rw [show L ψ₁ = canonicalContinuousToL2 hG _ from
      D.cuspidalL2Map_eq_canonicalContinuousToL2 C hD S.smooth hcalc S.matrix
        parabolicDynamic hG S.matrix_closed S.matrixDim_pos hKinf hle ψ₁]
    change canonicalContinuousToL2 hG (D.automorphicScaleTwistToCanonical C χ hD hG hχ φ) = _
    rfl
  rw [he]
  exact (D.mem_range_cuspidalL2Map_iff C hD S.smooth hcalc S.matrix parabolicDynamic hG
    S.matrix_closed S.matrixDim_pos hKinf S.compactAtInfinity.ge hle (L ψ₁)).mp ⟨ψ₁, rfl⟩

set_option maxHeartbeats 1200000 in
/-- The inverse-scale forms form the internal algebraic sum of the same
occurrences as the canonical Hilbert spectrum. -/
theorem formSummand_isInternal :
    DirectSum.IsInternal (formSummand S hD χ hχ) := by
  classical
  let hPD := parabolicDynamic.{0}
  let B := canonicalFullAEL2CuspidalSubmodule ℚ G centralSplitTorusCharacter hPD hG
  have hB : B = ⊤ := D.canonicalFullAEL2CuspidalSubmodule_eq_top hD hPD hG
  let : CompleteSpace B := (isClosed_canonicalFullAEL2CuspidalSubmodule ℚ G
    centralSplitTorusCharacter hPD hG).completeSpace_coe
  let P (i : S.Index) := (S.summand i).comap B.subtype
  have hClosed (i : S.Index) : IsClosed (P i : Set B) :=
    (S.irreducible i).1.preimage continuous_subtype_val
  let (i : S.Index) : CompleteSpace (P i) := (hClosed i).completeSpace_coe
  let e : B ≃ₗᵢ[ℂ] L₂ := LinearIsometryEquiv.ofSurjective B.subtypeₗᵢ
    fun x => ⟨⟨x, by rw [hB]; trivial⟩, rfl⟩
  have hP : (fun i => (S.summand i).map e.symm.toLinearEquiv.toLinearMap) = P := by
    funext i
    ext x
    rw [Submodule.mem_map_equiv]
    rfl
  have hSum : IsHilbertSum ℂ (fun i => ↥(P i)) (fun i => (P i).subtypeₗᵢ) := by
    rw [← hP]
    exact isHilbertSum_map_linearIsometryEquiv e.symm
      S.summand (fun i => (S.irreducible i).1) S.hilbertSum
  have hInvariant (i : S.Index) (g : AdelicGroupPoints ℚ G) (v : B) (hv : v ∈ P i) :
      (canonicalFullAEL2CuspidalSubrepresentation ℚ G centralSplitTorusCharacter hPD hG
        ).toRepresentation g v ∈ P i :=
    (S.irreducible i).2.2.1 g v.val hv
  let hcalc := adelicDifferentialCommutator_of_smooth ℚ G S.smooth
  let I := cuspidalImage S
  obtain ⟨hProjection, hDecompose, -⟩ :=
    groupSchemeCanonicalCuspidalAlgebraicDecomposition ℚ G hPD hG S.maximalCompact
      S.isMaximalCompact S.matrix S.matrixDim_pos S.matrix_closed S.smooth hcalc
      S.Index P hSum hInvariant
  obtain ⟨-, hI, -⟩ := groupSchemeCanonicalClassicalCuspidalClassBijection ℚ G hPD hG
    S.maximalCompact S.isMaximalCompact S.matrix S.matrixDim_pos S.matrix_closed S.smooth
  let T := D.automorphicScaleTwistToL2 C χ hD hG hχ
  have hT : Function.Injective T := D.automorphicScaleTwistToL2_injective C χ hD hG hχ
  have hmap (i : S.Index) : (S.formSummand hD χ hχ i).map T =
      S.summand i ⊓ canonicalL2FiniteSubmodule hG S.maximalCompact := by
    ext x
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hw⟩
      rw [← hw, (S.forms i).automorphicScaleTwistToL2_inverseScaleForms hD χ hχ]
      exact w.property
    · intro hx
      let w : ↥(S.summand i ⊓ canonicalL2FiniteSubmodule hG S.maximalCompact) := ⟨x, hx⟩
      exact ⟨_, ⟨w, rfl⟩, (S.forms i).automorphicScaleTwistToL2_inverseScaleForms hD χ hχ w⟩
  have hind : iSupIndep (S.formSummand hD χ hχ) := by
    have hm : iSupIndep (fun i => (S.formSummand hD χ hχ i).map T) := by
      simp only [hmap]
      exact S.hilbertSum.OrthogonalFamily.independent.mono fun _ => inf_le_left
    intro i
    rw [Submodule.disjoint_def]
    intro φ hφi hφsup
    apply hT
    rw [map_zero]
    apply (Submodule.disjoint_def.mp (hm i)) (T φ) (Submodule.mem_map_of_mem hφi)
    have hmem := Submodule.mem_map_of_mem (f := T) hφsup
    simp_rw [Submodule.map_iSup] at hmem
    exact hmem
  refine @DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ℂ _ S.Index _ Forms _ _ (S.formSummand hD χ hχ) hind ?_
  apply top_unique
  intro φ _
  let v : B := ⟨T φ, by rw [hB]; trivial⟩
  have hv : v ∈ I.comap B.subtype := S.scaleTwist_mem_cuspidalImage hD χ hχ φ
  obtain ⟨J, hJ⟩ := hDecompose v hv
  let w (i : S.Index) : ↥(S.summand i ⊓ canonicalL2FiniteSubmodule hG S.maximalCompact) :=
    ⟨((P i).starProjection v).val, (P i).starProjection_apply_mem v,
      (hI (hProjection i v hv)).1.2⟩
  let ψ (i : S.Index) := (S.forms i).inverseScaleForms hD χ hχ (w i)
  have hψ (i : S.Index) : ψ i ∈ S.formSummand hD χ hχ i := ⟨w i, rfl⟩
  have he : ∑ i ∈ J, ψ i = φ := by
    apply hT
    rw [map_sum]
    have hs := congrArg B.subtype hJ
    rw [map_sum] at hs
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hs
    exact (S.forms i).automorphicScaleTwistToL2_inverseScaleForms hD χ hχ (w i)
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hψ i)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum
