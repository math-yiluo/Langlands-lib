import Langlands.Stabilization.Spectral.LeviHeightDual
import Langlands.Stabilization.Spectral.SplitTraceProof
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermEquivariance
import Langlands.Global.InfiniteAdelicLeviWeightBasis
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Descent of the split trace pairing to parabolic logarithms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre

namespace Langlands.Stabilization.Spectral

/-- Express `B` in the span of the `L i` and take the same linear combination of the `R i`. -/
private theorem transferFromSpan {V W α : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : α → V →ₗ[ℝ] ℝ) (R : α → W →ₗ[ℝ] ℝ) (B : V →ₗ[ℝ] ℝ)
    (h : ∀ x, (∀ i, L i x = 0) → B x = 0) :
    ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ (t : ℝ) (x : V) (y : W), (∀ i, R i y = t * L i x) → ℓ y = t * B x := by
  have hker : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker B := fun x hx =>
    h x (fun i => (Submodule.mem_iInf _).mp hx i)
  have hb := FiniteDimensional.mem_span_of_iInf_ker_le_ker hker
  clear hker h
  induction hb using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    exact ⟨R i, fun _ _ _ he => he i⟩
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, fun t x y he => ?_⟩
    rw [LinearMap.add_apply, ha t x y he, hb t x y he, LinearMap.add_apply, mul_add]
  | smul r f _ hf =>
    obtain ⟨a, ha⟩ := hf
    refine ⟨r • a, fun t x y he => ?_⟩
    rw [LinearMap.smul_apply, ha t x y he, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

variable {F : Type} [Field F] [NumberField F] {G M P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [IsAffine M.X.left] [IsAffineHom M.X.hom]
  {d e N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  (hm : SmoothOfRelativeDimension e M.X.hom) (ρ : MatrixRepresentation G (Fin N))

/-- The weighted trace pairing with a fixed first argument, as a real linear form. -/
private def traceFunctional (A : smoothModel F d) :
    letI := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    smoothModel F d →ₗ[ℝ] ℝ := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let := realAlgebra F
  let := kernelRealModule F G
  let := kernelReal_isScalarTower F G
  let T : smoothModel F d →ₗ[ℝ] Matrix (Fin N) (Fin N) (InfiniteAdeleRing F) :=
    ((ρ.kernelDifferential (InfiniteAdeleRing F)).restrictScalars ℝ).comp (tangentKernelLinear F hs)
  exact
    { toFun := fun X => Algebra.trace ℝ (InfiniteAdeleRing F) (Matrix.trace (T A * T X))
      map_add' := fun X Y => by rw [map_add, mul_add, Matrix.trace_add, map_add]
      map_smul' := fun r X => by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, map_smul]; rfl }

private theorem adelicTangent_restrict (j : M ⟶ G) (Y : smoothModel F e) :
    adelicTangentMatrix F hs ρ (pointTangent F hm hs j Y) =
      adelicTangentMatrix F hm (j ≫ ρ) Y := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F M hm
  let := smoothChartedSpace F G hs
  unfold adelicTangentMatrix
  rw [tangentKernel_pointTangent]
  unfold MatrixRepresentation.kernelDifferential
  rw [Lie.targetMapLinear_comp]
  rfl

private theorem trace_restrict (j : M ⟶ G) (A Y : smoothModel F e) :
    weightedTangentPairing hs ρ (pointTangent F hm hs j A) (pointTangent F hm hs j Y) =
      weightedTangentPairing hm (j ≫ ρ) A Y := by
  unfold weightedTangentPairing
  rw [adelicTangent_restrict, adelicTangent_restrict]

set_option maxHeartbeats 1500000 in
/-- Orthogonality to the norm-one directions makes the pairing a function of the height. -/
private theorem factorThroughHeight [IsAffine P.X.left] (l : M ⟶ P) (hl : IsRationalLeviSubgroup l)
    (σ : MatrixRepresentation M (Fin N)) (A : smoothModel F e)
    (hA : ∀ Y, (∀ χ, infiniteCharacterLogDifferential F M hm χ Y = 0) →
      weightedTangentPairing hm σ A Y = 0) :
    letI := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    letI := smoothChartedSpace F M hm
    let I := 𝓘(ℝ, smoothModel F e)
    ∃ ℓ : RealCharacterDual F P →ₗ[ℝ] ℝ,
      ∀ b : ℝ → InfiniteAdelicGroupPoints F M, ContMDiff 𝓘(ℝ) I ∞ b → b 0 = 1 →
        (∀ s t, b (s + t) = b s * b t) → ∀ t : ℝ,
        ℓ (characterLog F P (AdelicGroupPoints.map F M P l (ofInfinite F M (b t)))) =
          t * weightedTangentPairing hm σ A (mfderiv 𝓘(ℝ) I b 0 1) := by
  intro I
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F M hm
  let D := fun χ : rationalCharacters P =>
    (infiniteCharacterLogDifferential F M hm (characterRestrict l χ)).toLinearMap
  let B := traceFunctional hm σ A
  have h (Y) (hY : ∀ χ, D χ Y = 0) : B Y = 0 := by
    apply hA
    intro ψ
    obtain ⟨χ, rfl⟩ := hl.characterRestrict_bijective.2 ψ
    exact hY χ
  obtain ⟨ℓ, hℓ⟩ := transferFromSpan D (dualEval F P) B h
  refine ⟨ℓ, fun b hb h0 hadd t => ?_⟩
  rw [characterLog_map]
  exact hℓ t (mfderiv 𝓘(ℝ) I b 0 1) _ fun χ =>
    characterLog_of_smoothOneParameter F M hm b hb h0 hadd t (characterRestrict l χ)

set_option maxHeartbeats 2000000 in
/-- Realize each parabolic height by a central ray and pair its velocity with all
Levi one-parameter subgroups using a single linear form on heights. -/
theorem leviHeightDual : LeviHeightDualStatement := by
  intro F _ _ G _ _ _ fam Q d N hs ρ hρ v I j L p
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let := smoothChartedSpace F (fam.M Q) (fam.leviSmooth Q)
  have hl := (fam.isCompatible Q).levi
  have hM := hl.isConnectedReductive
  let := hM.isAffineHom
  obtain ⟨e, he⟩ := (fam.standardPositiveLog Q).2
  let a := e.symm (Multiplicative.ofAdd v)
  have hv : characterLog F (fam.P Q) a.val = v := by
    rw [← he a, show e a = Multiplicative.ofAdd v from e.apply_symm_apply _]
    rfl
  obtain ⟨m, hm, hm'⟩ := fam.exists_canonical_preimage_of_positive Q a.property
  obtain ⟨c, hc, h0, hadd, hmem, h1⟩ :=
    exists_smooth_canonicalCentreRay (fam.leviSmooth Q) hM ⟨m, hm⟩
  let A : smoothModel F (fam.leviDim Q) := mfderiv 𝓘(ℝ) I c 0 1
  let σ : MatrixRepresentation (fam.M Q) (Fin N) := j ≫ ρ
  have hσ : IsClosedSubgroup σ :=
    (hl.isClosedSubgroup.comp (fam.isCompatible Q).parabolic.isClosedSubgroup).comp hρ
  have hC := isSplitComponent_canonicalComponent F (fam.M Q)
  have horth := (splitTrace (canonicalComponent F (fam.M Q)) hC.1.1.1
    hC.isCentralSplitTorus.isCentral (fam.leviSmooth Q) σ hσ c hc h0 (fun t => by
      rw [← canonicalSubgroup_eq_imageSubgroup]
      exact hmem t)).1
  obtain ⟨ℓ, hℓ⟩ := factorThroughHeight (fam.leviSmooth Q) (fam.l Q) hl σ A horth
  refine ⟨c, ℓ, hc, h0, hadd, hmem,
    fun t => fam.map_levi_mem_positiveSplitComponent Q (hmem t), ?_, ?_⟩
  · intro t
    have hlog : characterLog F (fam.M Q) (ofInfinite F (fam.M Q) (c t)) =
        t • characterLog F (fam.M Q) (ofInfinite F (fam.M Q) (c 1)) := by
      apply AddMonoidHom.ext
      intro χ
      change _ = t * characterLog F (fam.M Q) (ofInfinite F (fam.M Q) (c 1)) χ
      rw [characterLog_of_smoothOneParameter F _ (fam.leviSmooth Q) c hc h0 hadd,
        characterLog_of_smoothOneParameter F _ (fam.leviSmooth Q) c hc h0 hadd, one_mul]
    unfold p
    rw [characterLog_map, hlog, map_smul, ← characterLog_map, h1]
    exact congrArg (t • ·) ((congrArg (characterLog F (fam.P Q)) hm').trans hv)
  · intro b hb hb0 hbadd t
    refine (hℓ b hb hb0 hbadd t).trans ?_
    exact congrArg (t * ·) (trace_restrict hs (fam.leviSmooth Q) ρ j A
      (mfderiv 𝓘(ℝ) I b 0 1)).symm

end Langlands.Stabilization.Spectral
