import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Representation.Archimedean.RelativeCohomologyLocallyFiniteSum
import Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicCharacterAdmissible
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInjectivity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAutomorphicProjection
import Langlands.TraceFormula.IsotypicTrace.OccurrenceCoefficients

/-! # Finite spectral support of automorphic forms at a small level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel KottwitzGlobal KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [_root_.Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)
local notation "J" => (inverseOpposite U.obj).openSubgroup
local notation "hJ" => (inverseOpposite U.obj).isCompact
local notation "z" => D.positiveRealScalarStabilizer C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Auto" => D.automorphicCharacterForms C z χ₊
local notation "πa" => D.automorphicCharacterFiniteAction C z χ₊
local notation "Level" => Langlands.fixedVectors (R := ℂ) (V := Auto) πa (J).toSubgroup
local notation "δ" =>
  D.automorphicCharacterLevelLieAction C z χ₊ (D.positiveRealScalarStabilizer_ad C) (J).toSubgroup
local notation "ν₀" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real

private local instance : AddCommGroup Level := @Submodule.addCommGroup ℂ Auto _ _ _ (Level)
private local instance : Module ℂ Level := @Submodule.module ℂ Auto _ _ _ (Level)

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
  (S : QuotientSpectrum D.rationalInvolution μH ν hν)

local notation "V" => Lp ℂ 2 ν
local notation "jA" => D.kottwitzAutomorphicL2 C χ ν

private local instance (P : S.summands) : CompleteSpace P.val := (S.closed P).completeSpace_coe

set_option maxHeartbeats 2200000 in
/-- At a small finite level, only finitely many of the orthogonal spectral
projections of a given automorphic vector are nonzero. -/
theorem finite_support_kottwitzAutomorphicL2 (hD : D.IsDivision) (hχ : Continuous χ)
    (hsm : ∀ P : S.summands, HasMultiplierOneSmoothImages D C
      (multiplierOneMatrixAction D C (quotientLevelSummandRealAction σ μH ν hν S P J)))
    (φ : Level) :
    {P : S.summands | P.val.starProjection (jA φ.val) ≠ 0}.Finite := by
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  obtain ⟨m, Y, indices, hspan, hcompact, hcenter⟩ := D.exists_harrisNormOneAdaptedCasimir C hn
  let X : Fin m → LinearMap.ker ν₀ := fun i => ⟨Y i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hX : Submodule.span ℝ (Set.range X) = ⊤ := by
    apply Submodule.map_injective_of_injective (LinearMap.ker ν₀).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hspan
  let T : Module.End ℂ Level := ∑ i, δ ((1 : ℂ) ⊗ₜ[ℝ] (X i).val) ^ 2
  obtain ⟨p, hp, hpφ⟩ := exists_monic_aeval_cmHarrisCharacterSquareSum D C χ₊ X
    indices hcompact hcenter φ.val
  have hTA (a : Level) :
      (T a).val = cmHarrisCharacterSquareSum D C χ₊ X a.val := by
    simp only [T, cmHarrisCharacterSquareSum, LinearMap.sum_apply, Submodule.coe_sum,
      pow_two, Module.End.mul_apply]
    rfl
  have hzero : Polynomial.aeval T p φ = 0 := by
    apply Subtype.ext
    let iA : Level →ₗ[ℂ] Auto := (Level).subtype
    have h := intertwines_aeval_of_intertwines («V» := Level) (W := Auto) iA (S := T)
      (T := cmHarrisCharacterSquareSum D C χ₊ X) hTA p φ
    exact h.trans hpφ
  obtain ⟨components⟩ := cmHarrisCompactComponents D C U hD
  let E₀ := LinearMap.ker (Polynomial.aeval T p)
  let : Module.Finite ℂ E₀ :=
    finiteDimensional_cmHarrisAutomorphic_squareSumKernel D C χ₊ X components hX p hp
  let B : E₀ →ₗ[ℂ] V := (jA).comp ((Level).subtype.comp E₀.subtype)
  let R := B.range
  let : Module.Finite ℂ R := Module.Finite.range B
  have hR (P : S.summands) : P.val.starProjection (jA φ.val) ∈ R := by
    let pr := automorphicLevelProjection D C χ J hJ ν μH hν S P hχ (hsm P)
    have hT (a : Level) : pr (T a) = T (pr a) := by
      simp only [T, LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [automorphicLevelProjection_lie, automorphicLevelProjection_lie]
    have hpr : pr φ ∈ E₀ := by
      change Polynomial.aeval T p (pr φ) = 0
      rw [← intertwines_aeval_of_intertwines pr hT, hzero, map_zero]
    exact ⟨⟨pr φ, hpr⟩, kottwitzAutomorphicL2_projection D C χ J hJ ν μH hν S P hχ (hsm P) φ⟩
  let ι := {P : S.summands // P.val.starProjection (jA φ.val) ≠ 0}
  let v (P : ι) : R := ⟨P.val.val.starProjection (jA φ.val), hR P.val⟩
  have hv : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro P hP
      exact P.prop (congrArg Subtype.val hP)
    · intro P P' hPP'
      have hne : P.val ≠ P'.val := fun h => hPP' (Subtype.ext h)
      rw [Submodule.coe_inner]
      exact S.hilbertSum.OrthogonalFamily hne
        ⟨P.val.val.starProjection (jA φ.val), P.val.val.starProjection_apply_mem _⟩
        ⟨P'.val.val.starProjection (jA φ.val), P'.val.val.starProjection_apply_mem _⟩
  exact hv.finite

section Decomposition

attribute [local instance 100] LieRing.ofAssociativeRing

variable (hχ : Continuous χ)
  (hsm : ∀ P : S.summands, HasMultiplierOneSmoothImages D C
    (multiplierOneMatrixAction D C
      (quotientLevelSummandRealAction D.rationalInvolution μH ν hν S P (inverseOpposite U.obj).openSubgroup)))

local notation "κ" =>
  D.automorphicCharacterLevelKAction C z χ₊ (D.positiveRealScalarStabilizer_commute C) (J).toSubgroup
local notation "proj(" P ")" => automorphicLevelProjection D C χ J hJ ν μH hν S P hχ (hsm P)

/-- The image of the orthogonal spectral projection on the automorphic level space. -/
def cmHarrisAutomorphicSpectralSummand (P : S.summands) : Submodule ℂ Level :=
  (proj(P)).range

local notation "N" => cmHarrisAutomorphicSpectralSummand D C U χ μH ν hν S hχ hsm

private local instance (P : S.summands) : AddCommGroup (N P) :=
  @Submodule.addCommGroup ℂ Level _ _ _ (N P)

private local instance (P : S.summands) : Module ℂ (N P) :=
  @Submodule.module ℂ Level _ _ _ (N P)

/-- Compact translation on an automorphic spectral summand. -/
def cmHarrisAutomorphicSpectralSummandCompact (P : S.summands) :
    Representation ℂ (D.archimedeanCentralizer C) (N P) := by
  let R : Subrepresentation κ := ⟨N P, fun k b hb => by
    change b ∈ (proj(P)).range at hb
    obtain ⟨a, ha⟩ := hb
    change κ k b ∈ (proj(P)).range
    exact ⟨κ k a, (automorphicLevelProjection_compact D C χ J hJ ν μH hν S P hχ (hsm P) k a).trans
      (congrArg (κ k) ha)⟩⟩
  exact R.toRepresentation

/-- Right differentiation on an automorphic spectral summand. -/
def cmHarrisAutomorphicSpectralSummandLie (P : S.summands) :
    D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (N P) :=
  restrictLieAction δ (N P) fun X b hb => by
    change b ∈ (proj(P)).range at hb
    obtain ⟨a, ha⟩ := hb
    change δ X b ∈ (proj(P)).range
    exact ⟨δ X a, (automorphicLevelProjection_lie D C χ J hJ ν μH hν S P hχ (hsm P) X a).trans
      (congrArg (δ X) ha)⟩

local notation "κN" => cmHarrisAutomorphicSpectralSummandCompact D C U χ μH ν hν S hχ hsm
local notation "δN" => cmHarrisAutomorphicSpectralSummandLie D C U χ μH ν hν S hχ hsm

set_option maxHeartbeats 2400000 in
/-- The Hilbert projections give an algebraic locally finite decomposition of the
automorphic level space, compatible with the real compact and Lie actions. -/
def cmHarrisAutomorphicSpectralDecomposition (hD : D.IsDivision) :
    LocallyFiniteDecomposition (T := S.summands) («N» := fun P => ↥(N P)) κ δ κN δN := by
  let j : Level →ₗ[ℂ] V := (jA).comp (Level).subtype
  have hj : Function.Injective j :=
    fun _ _ h => Subtype.ext (D.kottwitzAutomorphicL2_injective C χ ν h)
  have hp (P : S.summands) (a : Level) : j (proj(P) a) = P.val.starProjection (j a) :=
    kottwitzAutomorphicL2_projection D C χ J hJ ν μH hν S P hχ (hsm P) a
  let inc (P : S.summands) : coefficientIntertwiners (κN P) (δN P) κ δ :=
    ⟨(N P).subtype, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  let pr (P : S.summands) : coefficientIntertwiners κ δ (κN P) (δN P) :=
    ⟨(proj(P)).rangeRestrict, mem_coefficientIntertwiners.mpr
      ⟨fun k a => Subtype.ext (automorphicLevelProjection_compact D C χ J hJ ν μH hν S P hχ (hsm P) k a),
        fun X a => Subtype.ext (automorphicLevelProjection_lie D C χ J hJ ν μH hν S P hχ (hsm P) X a)⟩⟩
  refine ⟨inc, pr, ?_, ?_, ?_⟩
  · intro P
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply hj
    obtain ⟨b, hb⟩ := a.prop
    change j (proj(P) a.val) = j a.val
    rw [← hb, hp P (proj(P) b), hp P b]
    exact (Submodule.starProjection_eq_self_iff (K := P.val)).mpr (P.val.starProjection_apply_mem _)
  · intro P P' hPP'
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply hj
    obtain ⟨b, hb⟩ := a.prop
    change j (proj(P) a.val) = j 0
    rw [← hb, hp P (proj(P') b), hp P' b, map_zero]
    apply (P.val.starProjection_apply_eq_zero_iff).mpr
    intro u hu
    exact S.hilbertSum.OrthogonalFamily hPP' ⟨u, hu⟩
      ⟨P'.val.starProjection (j b), P'.val.starProjection_apply_mem _⟩
  · intro a
    have hS := finite_support_kottwitzAutomorphicL2 D C U χ μH ν hν S hD hχ hsm a
    let F := hS.toFinset
    have hzero (P : S.summands) (hP : P ∉ F) : P.val.starProjection (j a) = 0 := by
      by_contra hn
      exact hP (hS.mem_toFinset.mpr hn)
    refine ⟨F, fun P hP => ?_, ?_⟩
    · apply Subtype.ext
      apply hj
      change j (proj(P) a) = j 0
      rw [hp, map_zero, hzero P hP]
    · apply hj
      change j (∑ P ∈ F, proj(P) a) = j a
      rw [map_sum]
      simp_rw [hp]
      have hsum : HasSum (fun P : S.summands => P.val.starProjection (j a)) (j a) :=
        Langlands.TraceFormula.IsotypicTrace.hasSum_starProjection_of_isHilbertSum
          (fun P : S.summands => P.val) S.hilbertSum (j a)
      exact (tsum_eq_sum hzero).symm.trans hsum.tsum_eq

end Decomposition

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
