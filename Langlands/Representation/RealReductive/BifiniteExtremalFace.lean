import Langlands.Representation.RealReductive.LanglandsClassification.ExtremalZeroLeviQuotient
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedRealizationFromDiscreteSeriesInputs
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionHermitianPairing
import Langlands.Representation.RealReductive.SplitTracePositivity

/-! # A strictly growing dual parameter from a negative ordinary exponent -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Langlands.Archimedean
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair
open private exists_extremalProjection from
  Langlands.Representation.RealReductive.LanglandsClassification.ExtremalChamberFace
universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

set_option maxHeartbeats 600000 in
/-- Retain the nonvanishing of the extremal direction when some exponent
is negative on the chamber. -/
theorem nonzero_extremal_face (hMin : P₀.IsMinimal) (s : Finset P₀.ComplexDual)
    {ξ : P₀.ComplexDual} (hξ : ξ ∈ s) {B : P₀.splitPart} (hB : B ∈ P₀.closedPositiveChamber)
    (hneg : (ξ B).re < 0) :
    ∃ ν ∈ s, ∃ (H : P₀.splitPart) (hH : H ∈ P₀.closedPositiveChamber), H ≠ 0 ∧
      let P := P₀.chamberPointParabolic hMin H
      let hFace := P₀.chamberPointStandardFace hMin hH
      let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
      (∀ A : P.splitPart, (hFace.restrictExponent ν A).re = -traceForm (H : 𝔸) (A : 𝔸)) ∧
      ∀ (μ : L.ComplexDual), hFace.joinExponents hMin (hFace.restrictExponent ν) μ ∈ s →
        ∀ B ∈ L.closedPositiveChamber, 0 ≤ (μ B).re := by
  obtain ⟨ν, hν, H, hH, hMax⟩ := exists_extremalProjection P₀ s ⟨ξ, hξ⟩
  have hne : H ≠ 0 := by
    intro hzero
    subst H
    have hb := hMax B (fun α hα _ => hB α hα) ξ hξ (by simp)
    change 0 ≤ (ξ B).re + traceForm (0 : 𝔸) (B : 𝔸) at hb
    rw [traceForm_zero_left, add_zero] at hb
    exact hneg.not_ge hb
  refine ⟨ν, hν, H, hH, hne, ?_, ?_⟩
  · intro A
    let P := P₀.chamberPointParabolic hMin H
    let hFace := P₀.chamberPointStandardFace hMin hH
    let T := hFace.inclusion A
    have hVan := (chamberPointRootKernel P₀ hMin H T).mp A.prop
    have hp := hMax T (fun α hα hαH => (hVan α hα hαH).ge) ν hν rfl
    change 0 ≤ (ν T).re + traceForm (H : 𝔸) (A : 𝔸) at hp
    have hn := hMax (-T) (fun α hα hαH => by rw [map_neg, hVan α hα hαH, neg_zero]) ν hν rfl
    rw [map_neg, Complex.neg_re] at hn
    change -(ν T).re + traceForm (H : 𝔸) (-(A : 𝔸)) ≥ 0 at hn
    have hNeg : traceForm (H : 𝔸) (-(A : 𝔸)) = -traceForm (H : 𝔸) (A : 𝔸) := by
      change P₀.splitTraceForm H (-T) = -P₀.splitTraceForm H T
      exact map_neg (P₀.splitTraceForm H) T
    rw [hNeg] at hn
    change (ν T).re = -traceForm (H : 𝔸) (A : 𝔸)
    linarith only [hp, hn]
  · intro μ hμ B hB
    let P := P₀.chamberPointParabolic hMin H
    let hFace := P₀.chamberPointStandardFace hMin hH
    let π := P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le
    let ξ := hFace.joinExponents hMin (hFace.restrictExponent ν) μ
    let T : P₀.splitPart := ⟨B, B.prop.1⟩
    have hProjB : P.splitProj (B : 𝔸) = 0 := LinearMap.mem_ker.mp B.prop.2
    have hZero : hFace.splitProjection T = 0 := Subtype.ext hProjB
    have hT : π T = B := by
      apply Subtype.ext
      change (B : 𝔸) - P.splitProj B = B
      rw [hProjB, sub_zero]
    have hξH : (ξ H).re = (ν H).re := by
      have hProjH : P.splitProj (H : 𝔸) = H := P.splitProj_of_mem P.regular_mem
      have hH' : hFace.inclusion (hFace.splitProjection H) = H := Subtype.ext hProjH
      have hπH : π H = 0 := by
        apply Subtype.ext
        change (H : 𝔸) - P.splitProj H = 0
        rw [hProjH, sub_self]
      change (ν (hFace.inclusion (hFace.splitProjection H)) + μ (π H)).re = (ν H).re
      rw [hH', hπH, map_zero, add_zero]
    have hDir (α : Module.Dual ℝ P₀.splitPart) (hα : α ∈ P₀.positiveRoots)
        (hαH : α H = 0) : 0 ≤ α T := by
      obtain ⟨β, hβ, hLift⟩ := (zeroLeviMinimalPositiveRoots P₀ P hMin hFace.splitPart_le α).mp
        ⟨hα, hαH⟩
      rw [← hLift, LinearMap.comp_apply, show π T = B from hT]
      exact hB β hβ
    have hTr := P.involutionTraceForm_sub_splitProj (B : 𝔸) P.regular_mem
    rw [hProjB, sub_zero, involutionTraceForm_comm, P.involutionTraceForm_of_split _ P.regular_mem,
      traceForm_comm] at hTr
    change 2 * traceForm (H : 𝔸) (B : 𝔸) = 0 at hTr
    have hNonneg := hMax T hDir ξ hμ hξH
    change 0 ≤ (ν (hFace.inclusion (hFace.splitProjection T)) + μ (π T)).re +
      traceForm (H : 𝔸) (B : 𝔸) at hNonneg
    rw [hZero, map_zero, map_zero, zero_add, show traceForm (H : 𝔸) (B : 𝔸) = 0 by linarith, hT,
      add_zero] at hNonneg
    exact hNonneg

end Langlands.RealReductive.ParabolicPair

namespace Langlands.RealReductive.BifiniteInduction
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R)

set_option maxHeartbeats 1000000 in
/-- A negative minimal exponent yields parabolic coinvariant data whose
Hermitian dual is in the positive cone with strictly positive regular value. -/
theorem growing_dual_of_negative
    (hTempered : ∀ P : ParabolicPair R,
      TemperedRealizationFromMinimalExponentsStatement.{u,v,w,w} P.zeroLevi)
    (hInner : R.IsInnerType) (hX : X.IsIrreducible)
    (P₀ : ParabolicPair R) (hMin : P₀.IsMinimal)
    (hFin : FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P₀ 1))
    {ξ : P₀.ComplexDual} (hξ : ξ ∈ X.splitCoinvariantExponents P₀)
    {B : P₀.splitPart} (hB : B ∈ P₀.closedPositiveChamber) (hneg : (ξ B).re < 0) :
    ∃ (P : ParabolicPair R) (_ : P₀.StandardFace P)
      (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
      IsLanglandsData P σ (P.hermitianDualExponent ν) ∧
      0 < (P.hermitianDualExponent ν P.regularElement).re ∧ P.HasParabolicCoinvariantMap σ ν X := by
  classical
  have hFinite := (X.splitCoinvariantSpectrum P₀ hFin).1
  have hMem (ν : P₀.ComplexDual) :
      ν ∈ hFinite.toFinset ↔ ν ∈ X.splitCoinvariantExponents P₀ := Set.Finite.mem_toFinset hFinite
  obtain ⟨ν₀, hν₀, H, hH, hne, hTrace, hNonneg⟩ :=
    P₀.nonzero_extremal_face hMin hFinite.toFinset ((hMem _).mpr hξ) hB hneg
  let P := P₀.chamberPointParabolic hMin H
  let hFace := P₀.chamberPointStandardFace hMin hH
  let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
  let ν := hFace.restrictExponent ν₀
  have hν : ν ∈ X.splitCoinvariantExponents P :=
    X.restrictExponent_mem_splitCoinvariantExponents hMin hFace ((hMem ν₀).mp hν₀)
  let D := X.splitCharacterRelations P ν
  let Q := X.splitCharacterCoinvariantModule P ν
  have hQ : Nontrivial Q.Space := Submodule.Quotient.nontrivial_iff.mpr hν
  obtain ⟨Y, f, hY, hf, hfSurj⟩ :=
    Q.irreducibleGKQuotient hQ (X.splitCharacterCoinvariantFiniteGeneration P hX ν)
  let S := f.comp D.mkQ
  have hSurj : Function.Surjective S := hfSurj.comp D.mkQ_surjective
  have hD := X.isIntertwiner_splitCharacterCoinvariantModule_mkQ P ν
  have hS : (X.zeroLeviCoinvariantModule P).IsIntertwiner Y S := by
    constructor
    · intro k q
      exact (congrArg f (hD.1 k q)).trans (hf.1 k (D.mkQ q))
    · intro Z q
      exact (congrArg f (hD.2 Z q)).trans (hf.2 Z (D.mkQ q))
  have hSplit (A : P.splitPart) (q : X.Space ⧸ X.nilradicalPower P 1) :
      S (X.nilradicalQuotientSplit P A q) = (ν A + (P.rho A : ℂ)) • S q := by
    calc
      S (X.nilradicalQuotientSplit P A q) = f ((ν A + (P.rho A : ℂ)) • D.mkQ q) :=
        congrArg (fun z : X.splitCharacterQuotient P ν => f z)
          (X.splitCharacterQuotient_scalar P ν A q)
      _ = (ν A + (P.rho A : ℂ)) • S q := f.map_smul _ _
  have hExponents : ∀ μ ∈ Y.splitCoinvariantExponents L, ∀ B ∈ L.closedPositiveChamber,
      0 ≤ (μ B).re := by
    intro μ hμ
    exact hNonneg μ ((hMem _).mpr (X.joinExponents_mem_splitCoinvariantExponents_of_surjective
      hMin hFace Y ν S hSurj (fun Z q => hS.2 ((1 : ℂ) ⊗ₜ[ℝ] Z) q) hSplit μ hμ))
  have hInnerP := P.zeroLevi_isInnerType (langlandsDecomposition 𝔸 G R P hInner).2.2.1
  have hAdmY :=
    Y.isAdmissible_of_isIrreducible_of_centralCharacterAdmissibility centralCharacterAdmissibility hInnerP hY
  obtain ⟨σ, hσ, ⟨e, he⟩, hTemp⟩ := hTempered P hInnerP Y hY hAdmY L
    (P₀.zeroLeviMinimalPair_isMinimal P hMin hFace.splitPart_le) hExponents
  have hReal (A : P.splitPart) : (P.hermitianDualExponent ν A).re = traceForm (H : 𝔸) (A : 𝔸) := by
    rw [ParabolicPair.hermitianDualExponent_apply, Complex.neg_re, Complex.conj_re,
      show (ν A).re = _ from hTrace A, neg_neg]
  have hCone : P.hermitianDualExponent ν ∈ P.positiveConeTranslate 0 := by
    intro α hα A hA
    have hDual := hA P.regularElement
    change traceForm (A : 𝔸) (H : 𝔸) = α P.regularElement at hDual
    change 0 < (P.hermitianDualExponent ν A).re
    rw [hReal, traceForm_comm (H : 𝔸) (A : 𝔸), hDual]
    exact hα.2
  have hPos : 0 < (P.hermitianDualExponent ν P.regularElement).re := by
    rw [hReal]
    exact P₀.traceForm_self_pos_of_mem H.prop (fun heq => hne (Subtype.ext heq))
  refine ⟨P, hFace, σ, ν, ⟨⟨hσ, hTemp⟩, hCone⟩, hPos, ?_⟩
  let A := e.toLinearMap.comp S
  have hA : A ≠ 0 := by
    obtain ⟨y, hy⟩ := @exists_ne Y.Space hY.1 0
    obtain ⟨q, rfl⟩ := hSurj y
    intro hZero
    apply hy (e.injective ?_)
    change A q = e 0
    rw [hZero, LinearMap.zero_apply, map_zero]
  refine ⟨A, hA, ?_, ?_, ?_⟩
  · intro k q
    exact (congrArg e (hS.1 k q)).trans (he.1 k (S q))
  · intro Z q
    let Zc := (1 : ℂ) ⊗ₜ[ℝ] Z
    exact (congrArg e (hS.2 Zc q)).trans (he.2 Zc (S q))
  · intro B q
    exact (congrArg e (hSplit B q)).trans (e.map_smul _ _)

end Langlands.RealReductive.BifiniteInduction
