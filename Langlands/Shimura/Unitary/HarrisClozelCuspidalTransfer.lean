import Langlands.Shimura.Unitary.HarrisClozelSpectralTransfer
import Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof

/-! # Global transfer from the cuspidal matching traces

`transfer_of_cuspidalMatchingTraces` selects, from the cuspidal matching traces of a division
algebra trace datum and the spectral inputs, a division summand whose local factors match the
cuspidal summand of the given realization, and concludes `HasGlobalTransfer`. -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 16000000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.Shimura.HarrisClozel

open Langlands.Analysis Langlands.Archimedean
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.DivisionHeckeClass
open Langlands.Automorphic.GeneralLinearLocalChart Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Shimura.FiniteUnitary
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open OperatorDeterminantSlice

attribute [local instance] globalTransferGLAffine globalTransferGLSmooth
  globalTransferRationalInvariantAddCommGroup globalTransferContinuousRationalAddCommGroup
  globalTransferFiniteSmoothAddCommGroup globalTransferAutomorphicFormsAddCommGroup
  globalTransferStableAddCommGroup globalTransferRealizationAddCommGroup
  globalTransferLocalRealizationAddCommGroup globalTransferLocalGLMeasurable
  globalTransferLocalGLBorel

section Transfer

variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]
  {r : ℕ} {v w : Langlands.Global.FinitePlace E}

set_option hygiene false in
local notation "Place" => Langlands.Global.FinitePlace E
set_option hygiene false in
local notation "D" => divisionGroup (E := E) (A := A)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
set_option hygiene false in
local notation "hGL" => isConnectedReductive_generalLinear E (Fin (r + 1))
set_option hygiene false in
local notation "eG" => GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)

attribute [local instance] transferMatrixTotallyDisconnected transferDivisionTotallyDisconnected

variable {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion E v) Δ₁] [Algebra (FiniteCompletion E w) Δ₂]
  [FiniteDimensional (FiniteCompletion E v) Δ₁] [FiniteDimensional (FiniteCompletion E w) Δ₂]
  [Algebra.IsCentral (FiniteCompletion E v) Δ₁] [Algebra.IsCentral (FiniteCompletion E w) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E v) Δ₁] [IsModuleTopology (FiniteCompletion E w) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]

attribute [local instance] transferLeftMeasurable transferRightMeasurable transferLeftBorel
  transferRightBorel

variable (C : DivisionAlgebraTraceData A r v w)
  (t₁ : CompletedAlgebra E A v ≃ₐ[FiniteCompletion E v] Δ₁)
  (t₂ : CompletedAlgebra E A w ≃ₐ[FiniteCompletion E w] Δ₂)
  (ν₁ : Measure Δ₁ˣ) (ν₂ : Measure Δ₂ˣ) [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]
  {hDG : IsConnectedReductive D}
  {Q : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E D))} [CompleteSpace Q]
  {R : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E GLₙ))} [CompleteSpace R]

variable (a : RestrictedTraceSummand hDG C.level C.compact (C.divisionTraceHaar t₁ t₂ ν₁ ν₂)
    (archimedeanChartHaar (finiteAlgebraInfiniteChart A C.infinite)) Q)
  (g : RestrictedTraceSummand hGL (integralOpenSubgroup E r)
    (isCompact_integralOpenSubgroup E r) (localHaar E r) (archimedeanChartHaar eG) R)
  {S : CuspidalOperatorRealization E r} (P : CuspidalSpectralPresentation.{0, 0} S)
  (B₁ : SmoothRep ℂ Δ₁ˣ) (B₂ : SmoothRep ℂ Δ₂ˣ)

set_option hygiene false in
local notation "srcModule" => fun p : Place => ModuleCat.of ℂ (P.localComponent p).Space
set_option hygiene false in
local notation "π" => fun p : Place => (P.localComponent p).representation
set_option hygiene false in
local notation "B" => fun p : Place => SmoothRep.of (g.ρ p) (g.admissible p).1

set_option maxHeartbeats 12000000 in
/-- Cuspidal matching traces for a division algebra trace datum, together with the spectral
and local inputs, select an irreducible division summand realizing the global transfer of a
cuspidal realization that is trivial on the split centre. -/
theorem transfer_of_cuspidalMatchingTraces
    [Algebra.IsCentral E A] [Nontrivial A]
    (hDG : IsConnectedReductive D)
    (hM : C.HasCuspidalMatchingTraces A parabolicDynamic hDG hGL t₁ t₂
      (matrixTraceHaar E r v) ν₁ (matrixTraceHaar E r w) ν₂)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hcompact : DivisionAlgebraUnitsCompactQuotientStatement)
    (hdecomp : GroupSchemeCompactQuotientL2DecompositionStatement.{0})
    (hfac : GroupSchemeL2RestrictedTraceFactorizationStatement)
    (hisolate : GeneralLinearDiscreteCuspidalHeckeIsolationStatement)
    (hfin : DivisionAlgebraHeckeClassFinitenessStatement)
    (hArch : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hsep : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0})
    (hLc : JacquetLanglandsMatchingTraceStatement.{0, 0, 0})
    (hLM : SupercuspidalCoefficientDivisionMatchingStatement.{0, 0, 0})
    (hdim : Module.finrank E A = (r + 1) ^ 2)
    (hdivision : ∀ a : A, a ≠ 0 → IsUnit a)
    (hv : IsDivisionAt E A v) (hw : IsDivisionAt E A w)
    (hd₁ : Module.finrank (FiniteCompletion E v) Δ₁ = (r + 1) ^ 2)
    (hd₂ : Module.finrank (FiniteCompletion E w) Δ₂ = (r + 1) ^ 2)
    {χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ} {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1}
    {hSχ : S.realization.HasCentralCharacter χ} {b : S.realization.UnitaryForm}
    {hb : ComputesBandInnerProduct S.realization b}
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) (hne : v ≠ w)
    (hPirr : ∀ p, (P.localComponent p).IsIrreducible)
    (hsq₁ : (P.localComponent v).IsSquareIntegrable)
    (hsq₂ : (P.localComponent w).IsSquareIntegrable)
    (hsc₁ : (P.localComponent v).IsSupercuspidal) :
    HasGlobalTransfer P hCST hDG v w χ hχ hSχ b hb := by
  let : ValuativeRel (FiniteCompletion E v) := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion E v) := (CompletionPadic.topologicalData v).localField
  have hdesc := hasPositiveDescent_of_isTrivialOnSplitCentre E r S hS
  have hcomp := exists_canonicalRealizationCompletion E r S χ hχ hSχ b hb hdesc
  obtain ⟨J, R, hRi, hRirr, hRD, hR, j, hj⟩ := CanonicalL2.exists_canonicalCuspidalHilbertSum_mem
    E (r + 1) parabolicDynamic hGL (cuspidalRealizationClosure E r S)
    (isIrreducibleSubrepresentation_cuspidalRealizationClosure E r S hS)
    (cuspidalRealizationClosure_le_canonicalFullAEL2CuspidalSubmodule E r S hdesc)
  have hc := CanonicalL2.compactSpace_divisionCanonicalPositiveQuotient E A hcompact hdivision hDG
  obtain ⟨I, Q, hQi, hQ⟩ := CanonicalL2.exists_isHilbertSum_irreducible_canonicalL2
    E D hdecomp centralSplitTorusCharacter hDG hc
  let : ∀ i : I, CompleteSpace (Q i) := fun i => (hQi i).1.completeSpace_coe
  let : ∀ j : J, CompleteSpace (R j) := fun j => (hRirr j).1.completeSpace_coe
  let Cusp := canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter parabolicDynamic hGL
  let : CompleteSpace Cusp :=
    (isClosed_canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter
      parabolicDynamic hGL).completeSpace_coe
  let : ∀ j : J, CompleteSpace (Submodule.comap Cusp.subtype (R j)) := fun j =>
    ((hRirr j).1.preimage continuous_subtype_val).completeSpace_coe
  have Gfac (k : J) : RestrictedTraceSummand hGL (integralOpenSubgroup E r)
      (isCompact_integralOpenSubgroup E r) (localHaar E r) (archimedeanChartHaar eG) (R k) :=
    Classical.choice (nonempty_generalLinearRestrictedTraceSummand E r hfac (R k) (hRirr k))
  have Dfac (i : I) : RestrictedTraceSummand hDG C.level C.compact
      (C.divisionTraceHaar t₁ t₂ ν₁ ν₂) (archimedeanChartHaar (finiteAlgebraInfiniteChart A C.infinite))
      (Q i) :=
    Classical.choice (nonempty_divisionRestrictedTraceSummand hfac C hDG t₁ t₂ ν₁ ν₂ (Q i) (hQi i))
  let Ω := C.exceptional ∪ (Gfac j).bad
  have hΩ : C.exceptional ⊆ Ω := Finset.subset_union_left
  let j₀ : {k : J // (Gfac k).HasFixedLinesOutside Ω} :=
    ⟨j, fun p hp => (Gfac j).fixed_line p (fun h => hp (Finset.mem_union_right _ h))⟩
  have hunique (k : {k : {k : J // (Gfac k).HasFixedLinesOutside Ω} //
      ∀ p : {p : Place // p ∉ Ω},
        (Gfac k.1).sphericalCharacter (k.2 p p.2) (SphericalTraceChart.ofGeneralLinear E r p) =
        (Gfac j₀.1).sphericalCharacter (j₀.2 p p.2) (SphericalTraceChart.ofGeneralLinear E r p)}) :
      k.1 = j₀ :=
    eq_index_of_same_sphericalCharacters hcomp P hPirr hisolate hS Gfac hRi hRirr Ω j₀ hj
      k.1 (fun p hp => k.2 ⟨p, hp⟩)
  have hbad (p : Place) (_hp : p ∈ Ω) :
      (∀ a : FiniteCompletion E p ⊗[E] A, a ≠ 0 → IsUnit a) ∨
        Nonempty (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
          Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) := by
    by_cases h₁ : p = v
    · exact Or.inl (h₁.symm ▸ hv)
    by_cases h₂ : p = w
    · exact Or.inl (h₂.symm ▸ hw)
    exact Or.inr ⟨C.split p h₁ h₂⟩
  let := finite_matchingInfiniteClass C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ hcomp P hPirr hfin hS
    inferInstance hdim hdivision hbad hQi hQ j₀ hj
  have e (p : Place) := Classical.choice
    ((Gfac j₀.1).nonempty_equiv_presentedLocalFactor hcomp P hPirr hj p)
  obtain ⟨B₁, hl₀⟩ := exists_completionJacquetLanglandsPair v r hJL (P.localComponent v) hsq₁ Δ₁ hd₁
  obtain ⟨B₂, hr₀⟩ := exists_completionJacquetLanglandsPair w r hJL (P.localComponent w) hsq₂ Δ₂ hd₂
  let Z (p : Place) := ModuleCat.of ℂ ((Gfac j₀.1).V p)
  have hl := completionJacquetLanglandsPair_of_equiv_left v r
    (X := srcModule v) (X' := Z v) (Y := ModuleCat.of ℂ B₁) B₁.representation hl₀ (e v)
  have hr := completionJacquetLanglandsPair_of_equiv_left w r
    (X := srcModule w) (X' := Z w) (Y := ModuleCat.of ℂ B₂) B₂.representation hr₀ (e w)
  have hB₁ := completionJacquetLanglandsPair_right v r (X := srcModule v) (π v) B₁ hl₀
  have hB₂ := completionJacquetLanglandsPair_right w r (X := srcModule w) (π w) B₂ hr₀
  have hsq := (isSquareIntegrable_iff_of_equiv (e v)).mp
    (isSquareIntegrable_completionRepresentation v r (P.localComponent v) hsq₁)
  have hsc := GeneralLinear.isSupercuspidal_of_equiv (e v)
    (isSupercuspidal_completionRepresentation v r (P.localComponent v) hsc₁)
  obtain ⟨i, hi⟩ := exists_matchingCuspidalFiniteSpectra C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ
    hQ hRD hR hArch hM hsep hLc j₀ hunique hne hd₂ B₁ B₂ hr hLM hl hsq hsc
    hB₁.2 hB₂.2 hB₁.1 hB₂.1
  exact transfer_of_spectralMatch (Q := Q i.1.1.1) (R := R j₀.1)
    C t₁ t₂ ν₁ ν₂ (Dfac i.1.1.1) (Gfac j₀.1) P B₁ B₂
    hcomp hCST (hQi i.1.1.1) hj hne e hl₀ hr₀ hi i.2

end Transfer

end Langlands.Shimura.HarrisClozel
