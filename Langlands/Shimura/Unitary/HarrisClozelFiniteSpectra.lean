import Langlands.Shimura.Unitary.HarrisClozelInfiniteTransfer
import Langlands.TraceFormula.DivisionAlgebraTraceHaar
import Langlands.TraceFormula.GeneralLinearSphericalIsolation

/-! # Finiteness of the matching spectral class for global Jacquet–Langlands -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 3600000
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

open Langlands.Analysis Langlands.Archimedean
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.DivisionHeckeClass Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary

variable {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]
  {r : ℕ} {p₁ p₂ : Langlands.Global.FinitePlace E}

local instance finiteSpectraAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance finiteSpectraSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
local notation "Place" => Langlands.Global.FinitePlace E
set_option hygiene false in
local notation "D" => divisionGroup (E := E) (A := A)
set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
set_option hygiene false in
local notation "hG" => isConnectedReductive_generalLinear E (Fin (r + 1))
set_option hygiene false in
local notation "L2D" => Lp ℂ 2 (canonicalMeasure E D)
set_option hygiene false in
local notation "L2G" => Lp ℂ 2 (canonicalMeasure E GLG)
set_option hygiene false in
local notation "hUG" => isCompact_integralOpenSubgroup E r

local instance finiteSpectraDivisionTotallyDisconnected (p : Place) :
    TotallyDisconnectedSpace (PlaceGroupPoints E D (.inr p)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

local instance finiteSpectraGeneralLinearTotallyDisconnected (p : Place) :
    TotallyDisconnectedSpace (PlaceGroupPoints E GLG (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace E r p

variable {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion E p₁) Δ₁] [Algebra (FiniteCompletion E p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]

local instance finiteSpectraLeftMeasurable : MeasurableSpace Δ₁ˣ := borel _
local instance finiteSpectraRightMeasurable : MeasurableSpace Δ₂ˣ := borel _
local instance finiteSpectraLeftBorel : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance finiteSpectraRightBorel : BorelSpace Δ₂ˣ := ⟨rfl⟩

variable (C : DivisionAlgebraTraceData A r p₁ p₂) {hD : IsConnectedReductive D}
  (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
  (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
  (ν₁ : Measure Δ₁ˣ) (ν₂ : Measure Δ₂ˣ)
  [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]

set_option hygiene false in
local notation "eG" => GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1)
set_option hygiene false in
local notation "eD" => finiteAlgebraInfiniteChart A C.infinite
set_option hygiene false in
local notation "μD" => C.divisionTraceHaar t₁ t₂ ν₁ ν₂

variable {I J : Type} {Q : I → Submodule ℂ L2D} {R : J → Submodule ℂ L2G}
  [∀ i, CompleteSpace (Q i)] [∀ j, CompleteSpace (R j)]
  (Dfac : ∀ i, RestrictedTraceSummand hD C.level C.compact μD (archimedeanChartHaar eD) (Q i))
  (Gfac : ∀ j, RestrictedTraceSummand hG (integralOpenSubgroup E r) hUG
    (localHaar E r) (archimedeanChartHaar eG) (R j))
  (Ω : Finset Place) (hΩ : C.exceptional ⊆ Ω)

set_option hygiene false in
local notation "W" => {p : Place // p ∉ Ω}
set_option hygiene false in
local notation "DFixed" => {i : I // (Dfac i).HasFixedLinesOutside Ω}
set_option hygiene false in
local notation "GFixed" => {j : J // (Gfac j).HasFixedLinesOutside Ω}
set_option hygiene false in
local notation "GChart" => fun p : Place => SphericalTraceChart.ofGeneralLinear E r p
set_option hygiene false in
local notation "DChart" => fun p : W => C.sphericalChart t₁ t₂ ν₁ ν₂ p (fun hp => p.2 (hΩ hp))
set_option hygiene false in
local notation "χD" => fun (i : DFixed) (p : W) => (Dfac i).sphericalCharacter (i.2 p p.2) (DChart p)
set_option hygiene false in
local notation "χG" => fun (j : GFixed) (p : W) => (Gfac j).sphericalCharacter (j.2 p p.2) (GChart p)
set_option hygiene false in
local notation "DClass" => fun j₀ : GFixed => {i : DFixed // ∀ p : W, χD i p = χG j₀ p}
set_option hygiene false in
local notation "σD" => fun i => (Dfac i).chartedInfiniteRepresentation eD
set_option hygiene false in
local notation "σG" => fun j => (Gfac j).chartedInfiniteRepresentation eG
set_option hygiene false in
local notation "DInfinite" => fun j₀ : GFixed =>
  {i : DClass j₀ // UnitarilyEquivalent (σD i.1.1) (σG j₀.1)}
set_option hygiene false in
local notation "splitOutside" => fun (p : Place) (hp : p ∉ Ω) =>
  C.split p (C.ne_left_of_notMem (fun h => hp (hΩ h))) (C.ne_right_of_notMem (fun h => hp (hΩ h)))

local instance finiteSpectraRationalGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance finiteSpectraContinuousGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance finiteSpectraFiniteSmoothGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance finiteSpectraFormsGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance finiteSpectraStableGroup (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance finiteSpectraRealizationGroup {F : Type} [Field F] [NumberField F] {n : ℕ}
    (S : OperatorRealization F n) : AddCommGroup S.Space := Submodule.addCommGroup _

open OperatorDeterminantSlice

variable {S : CuspidalOperatorRealization E r}
  {χ : IdeleClassGroup (𝓞 E) E →ₜ* ℂˣ} {hχ : ∀ z, ‖(χ z : ℂ)‖ = 1}
  {hSχ : S.realization.HasCentralCharacter χ} {b : S.realization.UnitaryForm}
  {hb : ComputesBandInnerProduct S.realization b}
  (hcomp : HasCanonicalRealizationCompletion E r S χ hχ hSχ b hb)
  (P : CuspidalSpectralPresentation.{0, 0} S)
  (hP : ∀ p, (P.localComponent p).IsIrreducible)

omit [CompactSpace (AdeleQuotient E)] in
private theorem hasDivisionSphericalCharacter (i : I) (p : W) (hi : (Dfac i).fixedDim p = 1) :
    HasSphericalHeckeCharacterOn (divisionL2LocalAction hD p.1 (splitOutside p.1 p.2))
      (Q i) ((Dfac i).sphericalCharacter hi (DChart p)) :=
  (Dfac i).hasSphericalHeckeCharacterOn hi (DChart p)

include hcomp P hP in
/-- Agreement of the spherical characters supplies the finite-place condition
in the Hecke class. -/
private theorem matchingSphericalHeckeCharacters
    (j : J) (hR₀ : R j = cuspidalRealizationClosure E r S) (hj : (Gfac j).HasFixedLinesOutside Ω)
    (i : I) (hi : (Dfac i).HasFixedLinesOutside Ω)
    (hχ : ∀ p : W, χD ⟨i, hi⟩ p = χG ⟨j, hj⟩ p)
    (p : Place) (hp : p ∉ Ω) :
    ∃ ξ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
      HasSphericalHeckeCharacterOn (divisionL2LocalAction hD p (splitOutside p hp)) (Q i) ξ ∧
      HasSphericalHeckeCharacterOn (S.realization.localRepresentation p) ⊤ ξ := by
  let q : W := ⟨p, hp⟩
  let ξD := χD ⟨i, hi⟩ q
  let ξG := χG ⟨j, hj⟩ q
  have heq : ξD = ξG := hχ q
  have hGχ := (Gfac j).hasSphericalHeckeCharacterOn_realization hcomp P hP hR₀ p (hj p hp)
  let hasξ (ξ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ) :=
    HasSphericalHeckeCharacterOn (divisionL2LocalAction hD p (splitOutside p hp)) (Q i) ξ
  have hDχ : hasξ ξD :=
    hasDivisionSphericalCharacter C t₁ t₂ ν₁ ν₂ Dfac Ω hΩ i q (hi p hp)
  exact ⟨ξG, Eq.mp (congrArg hasξ heq) hDχ, hGχ⟩

omit [CompactSpace (AdeleQuotient E)] in
/-- The common matrix action occurs isometrically in both quotient models. -/
private theorem chartedCommonOccurrence (j : J) (i : I) (he : UnitarilyEquivalent (σD i) (σG j)) :
    (∃ a : (Gfac j).H →ₗᵢ[ℂ] L2G, (∀ x, a x ∈ R j) ∧
      ∀ g x, a (σG j g x) = canonicalL2InfiniteAction E r g (a x)) ∧
    (∃ d : (Gfac j).H →ₗᵢ[ℂ] L2D, (∀ x, d x ∈ Q i) ∧
      ∀ g x, d (σG j g x) = divisionL2InfiniteAction hD C.infinite g (d x)) := by
  refine ⟨?_, ?_⟩
  · exact (Gfac j).chartedInfiniteOccurrence eG
  · exact (Dfac i).chartedInfiniteOccurrence_of_unitarilyEquivalent eD he

include hcomp P hP in
/-- A division summand in the matching spectral class has the spherical
characters and the archimedean constituent required by the finiteness statement. -/
theorem isInHeckeClass_of_spectralMatch
    (j : J) (hR₀ : R j = cuspidalRealizationClosure E r S) (hj : (Gfac j).HasFixedLinesOutside Ω)
    (i : I) (hi : (Dfac i).HasFixedLinesOutside Ω)
    (hχ : ∀ p : W, χD ⟨i, hi⟩ p = χG ⟨j, hj⟩ p)
    (he : UnitarilyEquivalent (σD i) (σG j)) :
    IsInHeckeClass hD S Ω splitOutside C.infinite (Q i) := by
  let H := (Gfac j).H
  let : NormedAddCommGroup H := (Gfac j).normH
  let : InnerProductSpace ℂ H := (Gfac j).innerH
  let : CompleteSpace H := (Gfac j).completeH
  let σ : InfiniteAdelicGL E (r + 1) →* (H →L[ℂ] H) := σG j
  have hσ : IsTopologicallyIrreducible σ :=
    ((Gfac j).chartedInfiniteRepresentation_irreducible eG).2
  have hocc := chartedCommonOccurrence C t₁ t₂ ν₁ ν₂ Dfac Gfac j i he
  let a : H →ₗᵢ[ℂ] L2G := hocc.1.choose
  let d : H →ₗᵢ[ℂ] L2D := hocc.2.choose
  have ha₀ (x : H) : a x ∈ cuspidalRealizationClosure E r S := hR₀ ▸ hocc.1.choose_spec.1 x
  exact isInHeckeClass_of_commonConstituent hD S Ω splitOutside C.infinite (Q i)
    (matchingSphericalHeckeCharacters C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ hcomp P hP j hR₀ hj i hi hχ)
    σ hσ a ha₀ hocc.1.choose_spec.2 d hocc.2.choose_spec.1 hocc.2.choose_spec.2

include hcomp P hP in
/-- The common spherical and archimedean spectral class of the cuspidal closure
on the division side injects into the class of the Hecke finiteness statement. -/
theorem finite_matchingInfiniteClass
    (hfin : DivisionAlgebraHeckeClassFinitenessStatement)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hcentral : Algebra.IsCentral E A) (hdim : Module.finrank E A = (r + 1) ^ 2)
    (hdivision : ∀ a : A, a ≠ 0 → IsUnit a)
    (hbad : ∀ p ∈ Ω, (∀ a : FiniteCompletion E p ⊗[E] A, a ≠ 0 → IsUnit a) ∨
      Nonempty (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (hQi : ∀ i, IsIrreducibleSubrepresentation
      (canonicalL2RightAction E D centralSplitTorusCharacter hD) (Q i))
    (hQ : IsHilbertSum ℂ (fun i => Q i) (fun i => (Q i).subtypeₗᵢ))
    (j₀ : GFixed) (hR₀ : R j₀.1 = cuspidalRealizationClosure E r S) :
    Finite (DInfinite j₀) := by
  have hF := hfin E r S hS A hcentral hdim hdivision hD Ω hbad
    splitOutside C.infinite I Q hQi hQ
  let : Finite {i : I // IsInHeckeClass hD S Ω splitOutside C.infinite (Q i)} :=
    hF.to_subtype
  let f (i : DInfinite j₀) : {j : I // IsInHeckeClass hD S Ω splitOutside C.infinite (Q j)} :=
    ⟨i.1.1.1, isInHeckeClass_of_spectralMatch C t₁ t₂ ν₁ ν₂ Dfac Gfac Ω hΩ
      hcomp P hP j₀.1 hR₀ j₀.2 i.1.1.1 i.1.1.2 i.1.2 i.2⟩
  refine Finite.of_injective f ?_
  intro i k hik
  have hik' : i.1.1.1 = k.1.1.1 := congrArg
    (fun x : {j : I // IsInHeckeClass hD S Ω splitOutside C.infinite (Q j)} => x.1) hik
  exact Subtype.ext (Subtype.ext (Subtype.ext hik'))

end Langlands.Shimura.HarrisClozel
