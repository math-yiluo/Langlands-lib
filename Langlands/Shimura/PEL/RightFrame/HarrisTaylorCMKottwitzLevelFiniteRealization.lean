import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSmoothLevelDifferential
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSummandSmoothImages
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum

/-! # Compact-finite realization of a finite-level summand -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.IsotypicTrace
open scoped Classical TensorProduct

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

private theorem isFiniteVector_comp {G K V : Type*} [Group G] [Group K] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (ι : K →* G)
    {v : V} (hv : FiniteVectors.IsFiniteVector ρ v) :
    FiniteVectors.IsFiniteVector (ρ.comp ι) v := by
  have hle : FiniteVectors.orbitSpan (ρ.comp ι) v ≤ FiniteVectors.orbitSpan ρ v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan ρ (ι k) v
  let : Module.Finite ℂ (FiniteVectors.orbitSpan ρ v) := hv
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)
local notation "K" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "e" => harrisNormOneMultiplierOneChart D C
local notation "z" => D.positiveRealScalarStabilizer C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Forms" => D.rationalCharacterFunctions C z χ₊
local notation "πf" => D.rationalCharacterFiniteAction C z χ₊

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)))

local notation "V" => Lp ℂ 2 ν
local notation "Pj" => (P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup : Submodule ℂ V)
local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "γ" => multiplierOneMatrixAction D C (quotientLevelSummandRealAction σ μH ν hν S P J)
local notation "γK" => (linearRepresentation γ).comp (K).subtype
local notation "Kact" => D.kottwitzQuotientCompactRepresentation C χ ν hν.right_invariant
local notation "realAction" => extendNormOneAction σ χ⁻¹ ((π).comp (MonoidHom.inl G₁ Gf))
local notation "Level" => Langlands.fixedVectors (R := ℂ) («V» := Forms) πf J.toSubgroup
local notation "hilbertLift" => smoothLevelL2 D C χ J hJ ν

private local instance : CompleteSpace P.val := (S.closed P).completeSpace_coe

local notation "prP" => P.val.starProjection

omit [T2Space H] [DiscreteTopology Λ] [CompactSpace Q] [SecondCountableTopology Gf]
  [LocallyCompactSpace Gf] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [IsScalarTower E F A] in
theorem quotientSummand_starProjection_rightRegular (a : H) (v : V) :
    prP (π a v) = π a (prP v) := by
  have hπ (g : H) :=
    (LinearMap.norm_map_iff_inner_map_map (π g).toLinearMap).mp
      (norm_quotientRightRegular_apply Λ ν hν.right_invariant g)
  exact starProjection_commute π hπ P.val a (S.invariant P a) (S.invariant P a⁻¹) v

omit [T2Space H] [DiscreteTopology Λ] [CompactSpace Q] [SecondCountableTopology Gf]
  [LocallyCompactSpace Gf] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [IsScalarTower E F A] in
theorem quotientSummand_starProjection_real (g : D.rationalInvolution.Points ℝ) (v : V) :
    prP (realAction g v) = realAction g (prP v) := by
  let a : H := (normalized σ g, 1)
  let c : ℂ := (χ⁻¹ (scalarCentral σ (scale σ g)) : ℂ)
  change prP (c • π a v) = c • π a (prP v)
  rw [map_smul, quotientSummand_starProjection_rightRegular D μH ν hν S P a v]

omit [T2Space H] [DiscreteTopology Λ] [CompactSpace Q] [SecondCountableTopology Gf]
  [LocallyCompactSpace Gf] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
theorem quotientSummand_starProjection_compact (k : D.archimedeanCentralizer C) (v : V) :
    prP (Kact k v) = Kact k (prP v) :=
  quotientSummand_starProjection_real D χ μH ν hν S P k.val v

omit [T2Space H] [DiscreteTopology Λ] [CompactSpace Q] [SecondCountableTopology Gf]
  [LocallyCompactSpace Gf] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] in
private theorem finiteVector_matrix_of_ambient (w : Pj) (hw : FiniteVectors.IsFiniteVector Kact w.val) :
    FiniteVectors.IsFiniteVector γK w := by
  let i := (harrisNormOnePairInclusion D C).groupHom
  let T : Representation.IntertwiningMap γK ((Kact).comp i) :=
    ⟨(Pj).subtype, fun k => by
      apply LinearMap.ext
      intro v
      let a := (e).symm k.val
      have ha : a.val.val = (i k).val := D.harrisNormOneGroupChart_symm_compact C k
      change π ((a.val, 1) : H) v.val =
        extendNormOneAction σ χ⁻¹ ((π).comp (MonoidHom.inl G₁ Gf)) (i k).val v.val
      rw [← ha, extendNormOneAction_apply_normOne]
      rfl⟩
  exact (FiniteVectors.isFiniteVector_map_iff T (Submodule.subtype_injective _) w).mp
    (isFiniteVector_comp Kact i hw)

omit [ν.IsOpenPosMeasure] in
/-- An ambient compact-finite vector in a fixed summand with smooth matrix images
has a smooth representative at the finite level. -/
theorem exists_smoothLevel_of_summand (hχ : Continuous χ)
    (hsm : HasMultiplierOneSmoothImages D C γ) (w : Pj)
    (hw : FiniteVectors.IsFiniteVector Kact w.val) :
    ∃ φ : Level, hilbertLift φ = w.val := by
  have hfin := finiteVector_matrix_of_ambient D C χ μH ν hν S P J w hw
  obtain ⟨g, f, hg, hf⟩ := exists_levelSummand_orbitRepresentatives
    D C μH ν hν S P J hJ hsm w hfin
  exact exists_smoothLevelL2_of_orbitRepresentatives D C χ J hJ ν μH hν
    hχ w.val w.prop.2 g hg f hf

/-- Orthogonal projection of a compact-finite class of a smooth level function
is again represented by a smooth level function. -/
theorem exists_smoothLevel_projection (hχ : Continuous χ)
    (hsm : HasMultiplierOneSmoothImages D C γ) (φ : Level)
    (hφ : FiniteVectors.IsFiniteVector Kact (hilbertLift φ)) :
    ∃ ψ : Level, hilbertLift ψ = prP (hilbertLift φ) := by
  have hfixed : prP (hilbertLift φ) ∈ quotientLevelFixed σ μH ν hν J.toSubgroup := by
    intro k hk
    have h := smoothLevelL2_fixed D C χ J hJ ν hν.right_invariant φ hk
    change π ((1, k) : H) (prP (hilbertLift φ)) = prP (hilbertLift φ)
    rw [← quotientSummand_starProjection_rightRegular D μH ν hν S P, h]
  have hmem : prP (hilbertLift φ) ∈ P.val := P.val.starProjection_apply_mem _
  let w : Pj := ⟨prP (hilbertLift φ), hmem, hfixed⟩
  let Proj : (Kact).IntertwiningMap Kact :=
    ⟨(prP).toLinearMap, fun k => LinearMap.ext
      (quotientSummand_starProjection_compact D C χ μH ν hν S P k)⟩
  exact exists_smoothLevel_of_summand D C χ μH ν hν S P J hJ hχ hsm w (hφ.map Proj)

omit [T2Space H] [DiscreteTopology Λ] [SecondCountableTopology Gf]
  [LocallyCompactSpace Gf] [ν.IsOpenPosMeasure] in
/-- The lift of an orthogonally projected vector has the projection of the
original Lie derivative as its Hilbert class. -/
theorem smoothLevelL2_projection_lie (hχ : Continuous χ) (φ ψ : Level)
    (hψ : hilbertLift ψ = prP (hilbertLift φ)) (X : D.realLieAlgebra) :
    hilbertLift (smoothLevelLieAction D C χ J ((1 : ℂ) ⊗ₜ[ℝ] X) ψ) =
      prP (hilbertLift (smoothLevelLieAction D C χ J ((1 : ℂ) ⊗ₜ[ℝ] X) φ)) := by
  let g (t : ℝ) := D.pointsExp C (t • X)
  have hA := ((prP).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_smoothLevelL2 D C χ J hJ ν hν.right_invariant hχ X φ)
  have hB := hasDerivAt_smoothLevelL2 D C χ J hJ ν hν.right_invariant hχ X ψ
  have he : (fun t : ℝ => realAction (g t) (hilbertLift ψ)) =
      (fun t : ℝ => prP (realAction (g t) (hilbertLift φ))) := by
    funext t
    rw [hψ, quotientSummand_starProjection_real D χ μH ν hν S P]
  rw [he] at hB
  exact hB.unique hA

end Langlands.Shimura.KottwitzGlobal
