import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLCharts
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLSummand
import Langlands.Shimura.Unitary.HarrisClozelFiniteSpectra
import Langlands.Automorphic.CanonicalCuspidalHilbertSum
import Langlands.Automorphic.CanonicalL2CompactHilbertSum
import Langlands.Global.InfiniteAdeleMatrixChart
import Langlands.TraceFormula.DivisionAlgebraCuspidalSpectralSelection
import Langlands.TraceFormula.DivisionAlgebraRestrictedSummands

/-! # Global transfer from matching restricted trace summands

`HasGlobalTransfer` collects the conclusion of the Harris–Clozel global Jacquet–Langlands
statement for one cuspidal realization: one closed irreducible summand of the canonical
quotient `L²` of the division group with the prescribed local transfers at every finite place
and the prescribed archimedean constituent. `transfer_of_spectralMatch` derives it from a
division summand whose local factors match those of a matrix summand. -/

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

local instance globalTransferGLAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance globalTransferGLSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local instance globalTransferRationalInvariantAddCommGroup
    (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance globalTransferContinuousRationalAddCommGroup
    (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance globalTransferFiniteSmoothAddCommGroup
    (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance globalTransferAutomorphicFormsAddCommGroup
    (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance globalTransferStableAddCommGroup
    (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance globalTransferRealizationAddCommGroup {F : Type} [Field F] [NumberField F]
    {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space := Submodule.addCommGroup _
local instance globalTransferLocalRealizationAddCommGroup {F : Type} [Field F] [NumberField F]
    {n : ℕ} {p : Langlands.Global.FinitePlace F} (π : LocalRealization F n p) :
    AddCommGroup π.Space := Submodule.addCommGroup _

local instance globalTransferLocalGLMeasurable {F : Type} [Field F] [NumberField F] {n : ℕ}
    (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (Langlands.GeneralLinear n (FiniteCompletion F p)) := borel _

local instance globalTransferLocalGLBorel {F : Type} [Field F] [NumberField F] {n : ℕ}
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (Langlands.GeneralLinear n (FiniteCompletion F p)) := ⟨rfl⟩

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

local instance transferMatrixTotallyDisconnected (p : Place) :
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr p)) :=
  Langlands.Automorphic.GeneralLinearLocalChart.totallyDisconnectedSpace E r p
local instance transferDivisionTotallyDisconnected (p : Place) :
    TotallyDisconnectedSpace (PlaceGroupPoints E D (.inr p)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

variable {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion E v) Δ₁] [Algebra (FiniteCompletion E w) Δ₂]
  [FiniteDimensional (FiniteCompletion E v) Δ₁] [FiniteDimensional (FiniteCompletion E w) Δ₂]
  [Algebra.IsCentral (FiniteCompletion E v) Δ₁] [Algebra.IsCentral (FiniteCompletion E w) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E v) Δ₁] [IsModuleTopology (FiniteCompletion E w) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]

local instance transferLeftMeasurable : MeasurableSpace Δ₁ˣ := borel _
local instance transferRightMeasurable : MeasurableSpace Δ₂ˣ := borel _
local instance transferLeftBorel : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance transferRightBorel : BorelSpace Δ₂ˣ := ⟨rfl⟩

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

/-- The global transfer conditions for a fixed realization, presentation and division group:
one closed irreducible summand of the canonical quotient `L²` of the division group with a
division local transfer at `v` and `w`, a split local transfer at every other finite place, and
a common archimedean constituent with the band completion of the realization. -/
abbrev HasGlobalTransfer
    (hCST : CentralSplitTorusCharacterStatement.{0}) (hDG : IsConnectedReductive D)
    (v w : Place)
    (χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct S.realization b) : Prop :=
  ∃ T : Subrepresentation (canonicalL2RightAction E D hCST hDG), IsClosedIrreducible T ∧
    (∀ p : Place, ∃ (Y : ModuleCat ℂ) (τp : Representation ℂ (PlaceGroupPoints E D (.inr p)) Y),
      τp.IsIrreducible ∧ IsAdmissible τp ∧
      (∃ f : τp.IntertwiningMap (T.toRepresentation.comp (ofPlace E D (.inr p))),
        Function.Injective f) ∧
      ((p = v ∨ p = w) → IsDivisionLocalTransfer (A := A) p (srcModule p) (π p) Y τp) ∧
      (p ≠ v → p ≠ w → IsSplitLocalTransfer (A := A) p (srcModule p) (π p) Y τp)) ∧
    IsInfiniteTransfer (A := A) (adelicCompletion S χ hχ hSχ b hb).action T.toRepresentation

/-- The spectral matching conditions give the transfer predicates for the same
closed summand of the canonical quotient at every place. -/
theorem transfer_of_spectralMatch
    {χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ} {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1}
    {hSχ : S.realization.HasCentralCharacter χ} {b : S.realization.UnitaryForm}
    {hb : ComputesBandInnerProduct S.realization b}
    (hcomp : HasCanonicalRealizationCompletion E r S χ hχ hSχ b hb)
    (hCST : CentralSplitTorusCharacterStatement.{0})
    (hQ : IsIrreducibleSubrepresentation (canonicalL2RightAction E D hCST hDG) Q)
    (hR : R = cuspidalRealizationClosure E r S) (hne : v ≠ w)
    (e : ∀ p : Place, (π p).Equiv ((g.ρ p).comp (matrixTraceChart (r := r) p).symm.toMonoidHom))
    (hl : completionJacquetLanglandsPair v (r + 1) Δ₁ (srcModule v) (ModuleCat.of ℂ B₁)
      (π v) B₁.representation)
    (hr : completionJacquetLanglandsPair w (r + 1) Δ₂ (srcModule w) (ModuleCat.of ℂ B₂)
      (π w) B₂.representation)
    (hfinite : ∀ p : Place, Nonempty ((a.ρ p).Equiv
      (matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p).representation))
    (hinfinite : UnitarilyEquivalent
      (a.chartedInfiniteRepresentation (finiteAlgebraInfiniteChart A C.infinite))
      (g.chartedInfiniteRepresentation eG)) :
    HasGlobalTransfer P hCST hDG v w χ hχ hSχ b hb := by
  let T := subrepresentationOfIrreducible hQ
  refine ⟨T, isClosedIrreducible_subrepresentationOfIrreducible hQ, ?_, ?_⟩
  · intro p
    let Y := ModuleCat.of ℂ (a.V p)
    obtain ⟨j, hj, hmem, hact⟩ := a.localOccurrence p
    refine ⟨Y, a.ρ p, a.irreducible p, a.admissible p,
      exists_localIntertwiningMap_of_range_le T _ (a.irreducible p) j hj hmem hact, ?_, ?_⟩
    · intro h
      rcases h with h | h
      · subst p
        have he := hfinite v
        rw [matchingLocalRepresentation_left C t₁ t₂ B B₁ B₂] at he
        obtain ⟨f⟩ := he
        exact isDivisionLocalTransfer_of_equiv v r t₁ (X := srcModule v) (Y := Y)
          (Z := ModuleCat.of ℂ B₁) (π v) B₁.representation (a.ρ v) hl f.symm
      · subst p
        have he := hfinite w
        rw [matchingLocalRepresentation_right C t₁ t₂ B B₁ B₂ hne] at he
        obtain ⟨f⟩ := he
        exact isDivisionLocalTransfer_of_equiv w r t₂ (X := srcModule w) (Y := Y)
          (Z := ModuleCat.of ℂ B₂) (π w) B₂.representation (a.ρ w) hr f.symm
    · intro h₁ h₂
      have he := hfinite p
      rw [matchingLocalRepresentation_split C t₁ t₂ B B₁ B₂ h₁ h₂] at he
      obtain ⟨f⟩ := he
      exact isSplitLocalTransfer_of_equiv p r (C.split p h₁ h₂) (X := srcModule p) (Y := Y)
        (π p) (g.ρ p) (a.ρ p) (e p) f
  · let σ := g.chartedInfiniteRepresentation eG
    have hσ := (g.chartedInfiniteRepresentation_irreducible eG).2
    obtain ⟨c, hc, hact₁⟩ := g.chartedInfiniteOccurrence eG
    obtain ⟨d, hd, hact₂⟩ := a.chartedInfiniteOccurrence_of_unitarilyEquivalent
      (finiteAlgebraInfiniteChart A C.infinite) hinfinite
    exact isInfiniteTransfer_of_canonicalConstituent hcomp C.infinite T σ hσ c
      (fun x => hR ▸ hc x) hact₁ d hd hact₂

end Transfer

end Langlands.Shimura.HarrisClozel
