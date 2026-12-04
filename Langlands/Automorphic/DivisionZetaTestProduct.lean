import Langlands.Automorphic.DivisionZetaLocalFourier
import Langlands.Global.Factors.CuspidalPairPoleAdditiveInputs
import Langlands.Global.RankinSelberg.ArchimedeanExactFourierProducts
import Langlands.TraceFormula.DivisionComplementCharacter

/-! # The finite-block products for a global division zeta test and its Fourier transform -/

noncomputable section

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.HeckeFunctionalEquation Langlands.Global.RankinSelbergGlobal
open Langlands.Global.RankinSelbergGlobal.EqualSchwartzTensor
open Langlands.GroupScheme Langlands.TraceFormula Langlands.HarmonicAnalysis
open Langlands.Automorphic.DivisionHeckeClass

set_option allowUnsafeReducibility true in
attribute [local reducible] finitePlaceSelection

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "d" => Module.finrank F A
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "B" => AdelicAlgebra F A
local notation "L" p:max => FiniteCompletion F p ⊗[F] A
local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

private local instance algebraTop (p : FinitePlace F) : TopologicalSpace (L p) :=
  moduleTopology (FiniteCompletion F p) (L p)

private local instance zetaTestAlgebraBorel (p : FinitePlace F) : MeasurableSpace (L p) := placeBorel p

variable (S : Finset (FinitePlace F))

local notation "sel" => finitePlaceSelection F S
local notation "C" => finiteFactorComplement F G sel

/-- The exterior part of a row test. It uses the lattice indicator at the finite places
outside the block and the given functions at all infinite places. -/
def rowExteriorFactor (aR : RP → (Fin d → ℝ) → ℂ) (aC : CP → (Fin d → ℂ) → ℂ)
    (x : RowVector F d) : ℂ :=
  (integralOutside F d S).indicator
    (fun X => (∏ v, aR v (realRowCoordinates F d v X)) *
      ∏ v, aC v (complexRowCoordinates F d v X)) x

omit [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A] in
private theorem rowExteriorFactor_congr (aR : RP → (Fin d → ℝ) → ℂ)
    (aC : CP → (Fin d → ℂ) → ℂ) {x y : RowVector F d}
    (h : ∀ i ∉ Set.range sel, ∀ j, adeleProjection F i (x 0 j) = adeleProjection F i (y 0 j)) :
    rowExteriorFactor F A S aR aC x = rowExteriorFactor F A S aR aC y := by
  have hi (v : NumberField.InfinitePlace F) : Sum.inl v ∉ Set.range sel := by
    rintro ⟨p, hp⟩
    change (Sum.inr p.val : Place F) = Sum.inl v at hp
    cases hp
  have hR (v : RP) : realRowCoordinates F d v x = realRowCoordinates F d v y := by
    funext j
    change NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal v.2
        (adeleProjection F (.inl v.1) (x 0 j)) =
      NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal v.2
        (adeleProjection F (.inl v.1) (y 0 j))
    rw [h _ (hi v.1)]
  have hC (v : CP) : complexRowCoordinates F d v x = complexRowCoordinates F d v y := by
    funext j
    change NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2
        (adeleProjection F (.inl v.1) (x 0 j)) =
      NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2
        (adeleProjection F (.inl v.1) (y 0 j))
    rw [h _ (hi v.1)]
  have hI : x ∈ integralOutside F d S ↔ y ∈ integralOutside F d S := by
    have he (v : FinitePlace F) (hv : v ∉ S) : localCoordinates F d v x = localCoordinates F d v y :=
      funext fun j => h (.inr v) (by rintro ⟨p, hp⟩; exact hv ((Sum.inr_injective hp) ▸ p.property)) j
    constructor <;> intro H v hv j
    · rw [← he v hv]
      exact H v hv j
    · rw [he v hv]
      exact H v hv j
  by_cases hx : x ∈ integralOutside F d S
  · simp only [rowExteriorFactor, Set.indicator_of_mem hx, Set.indicator_of_mem (hI.mp hx), hR, hC]
  · simp only [rowExteriorFactor, Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (fun hy => hx (hI.mpr hy))]

omit [Algebra.IsCentral F A] in
private theorem eval_inserted (z : ∀ p : S, PlaceGroupPoints F G (.inr p.val)) (k : C) (p : S) :
    evalAlgebra F A (.inr p.val) (adelicUnitEquiv F A (insertFiniteFactors F G sel z * k.val)).val =
      (placeUnitChart (A := A) p.val (z p)).val := by
  have hz : atPlace F G (.inr p.val) (insertFiniteFactors F G sel z) = z p :=
    atPlace_insertFiniteFactors F G sel z p
  have hk : atPlace F G (.inr p.val) k.val = 1 :=
    (mem_finiteFactorComplement F G sel k.val).mp k.property p
  rw [evalAlgebra_adelicUnitEquiv, map_mul, hz, hk, mul_one]
  rfl

omit [Algebra.IsCentral F A] in
private theorem eval_outside_inserted (z : ∀ p : S, PlaceGroupPoints F G (.inr p.val)) (k : C)
    (i : Place F) (hi : i ∉ Set.range sel) :
    evalAlgebra F A i (adelicUnitEquiv F A (insertFiniteFactors F G sel z * k.val)).val =
      evalAlgebra F A i (adelicUnitEquiv F A k.val).val := by
  have hout : atPlace F G i (insertFiniteFactors F G sel z) = 1 :=
    atPlace_insertFiniteFactors_of_notMem F G sel z hi
  rw [evalAlgebra_adelicUnitEquiv, evalAlgebra_adelicUnitEquiv, map_mul, hout, one_mul]

/-- The chosen finite-place tests and the common archimedean factors give a global
Schwartz–Bruhat test, with exact finite-block product formulas for both the test and its
Fourier transform on the unit group. In both formulas the complementary factor depends
only on the archimedean tests and the elements of the complementary group. -/
def DivisionZetaTestProductStatement : Prop :=
  standardGlobalAdditiveSupport F ⊆ S →
  ∀ (ΦR : RP → SchwartzMap (Fin d → ℝ) ℂ) (ΦC : CP → SchwartzMap (Fin d → ℂ) ℂ),
    ∃ (Φext ΦdualExt : C → ℂ), ∀ (φ : ∀ p : S, SchwartzBruhat (L p.val)),
      ∃ Φ : B → ℂ, IsSchwartzBruhat F A Φ ∧
      Φ = restrictedTensor F d S ΦR ΦC
        (extendFiniteRowTests F d S fun p => finiteZetaRowTest F A p.val (φ p)) ∘ rowCoordinates F A ∧
      ∀ (z : ∀ p : S, PlaceGroupPoints F G (.inr p.val)) (k : C),
        let x := (adelicUnitEquiv F A (insertFiniteFactors F G sel z * k.val)).val
        Φ x = (∏ p, φ p (placeUnitChart (A := A) p.val (z p)).val) * Φext k ∧
        fourier F A Φ x =
          (∏ p, simpleFourier (finiteZetaCharacter F p.val) (reducedDegree F A)
            (finiteZetaAddHaar F A p.val) (φ p) (placeUnitChart (A := A) p.val (z p)).val) *
            ΦdualExt k

set_option maxHeartbeats 1500000 in
/-- Apply the exact row Fourier product and change the selected row factors back to their
local algebra coordinates. -/
theorem divisionZetaTestProduct : DivisionZetaTestProductStatement F A S := by
  intro hS ΦR ΦC
  classical
  let : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let AR := fun v : RP => (ΦR v : (Fin d → ℝ) → ℂ)
  let AC := fun v : CP => (ΦC v : (Fin d → ℂ) → ℂ)
  let DR := fun v : RP => ArchimedeanLocal.realFourierTransform 1 (ΦR v)
  let DC := fun v : CP => ArchimedeanLocal.complexFourierTransform 1 (ΦC v)
  let ext := rowExteriorFactor F A S AR AC
  let extdual := rowExteriorFactor F A S DR DC
  refine ⟨fun k => ext (rowCoordinates F A (adelicUnitEquiv F A k.val).val),
    fun k => extdual (traceFrequencyRow F A (adelicUnitEquiv F A k.val).val), ?_⟩
  intro φ
  let tests (p : S) := finiteZetaRowTest F A p.val (φ p)
  let rowTest := restrictedTensor F d S ΦR ΦC (extendFiniteRowTests F d S tests)
  let Φ := rowTest ∘ rowCoordinates F A
  refine ⟨Φ, ?_, rfl, ?_⟩
  · have h := restrictedTensor_mem_schwartzBruhat F d S ΦR ΦC _
      (extendFiniteRowTests_test F d S tests)
    simpa [IsSchwartzBruhat, Φ, Function.comp_def] using h
  intro z k x
  let y := (adelicUnitEquiv F A k.val).val
  have hcoord (i : Place F) (hi : i ∉ Set.range sel) (j : Fin d) :
      adeleProjection F i (rowCoordinates F A x 0 j) =
        adeleProjection F i (rowCoordinates F A y 0 j) := by
    rw [adeleProjection_rowCoordinates, adeleProjection_rowCoordinates,
      eval_outside_inserted F A S z k i hi]
  have hfreq (i : Place F) (hi : i ∉ Set.range sel) (j : Fin d) :
      adeleProjection F i (traceFrequencyRow F A x 0 j) =
        adeleProjection F i (traceFrequencyRow F A y 0 j) := by
    rw [adeleProjection_traceFrequencyRow, adeleProjection_traceFrequencyRow,
      eval_outside_inserted F A S z k i hi]
  have hr (p : S) : localCoordinates F d p.val (rowCoordinates F A x) =
      finiteZetaRowChart F A p.val (placeUnitChart (A := A) p.val (z p)).val := by
    funext j
    change adeleProjection F (.inr p.val) (rowCoordinates F A x 0 j) = _
    rw [adeleProjection_rowCoordinates, eval_inserted, finiteZetaRowChart_apply]
    rfl
  have hd (p : S) : localCoordinates F d p.val (traceFrequencyRow F A x) =
      localTraceFrequency F A p.val (placeUnitChart (A := A) p.val (z p)).val := by
    funext j
    change adeleProjection F (.inr p.val) (traceFrequencyRow F A x 0 j) = _
    rw [adeleProjection_traceFrequencyRow, eval_inserted]
    rfl
  constructor
  · have hex : ext (rowCoordinates F A x) = ext (rowCoordinates F A y) :=
      rowExteriorFactor_congr F A S AR AC hcoord
    change Φ x = _ * ext (rowCoordinates F A y)
    rw [← hex]
    have hfin : ∏ q ∈ S, extendFiniteRowTests F d S tests q
        (localCoordinates F d q (rowCoordinates F A x)) =
          ∏ p : S, φ p (placeUnitChart (A := A) p.val (z p)).val := by
      rw [← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [extendFiniteRowTests_apply, hr]
      exact finiteZetaRowTest_apply_chart F A p.val (φ p) _
    change restrictedTensor F d S ΦR ΦC (extendFiniteRowTests F d S tests) (rowCoordinates F A x) = _
    rw [restrictedTensor]
    by_cases h : rowCoordinates F A x ∈ integralOutside F d S
    · simp only [Set.indicator_of_mem h, archimedeanTensor_apply, ext, rowExteriorFactor, AR, AC]
      rw [hfin]
      change ((∏ v, ΦR v (realRowCoordinates F d v (rowCoordinates F A x))) *
          ∏ w, ΦC w (complexRowCoordinates F d w (rowCoordinates F A x))) * _ = _
      ring
    · simp [Set.indicator_of_notMem h, ext, rowExteriorFactor]
  · have hex : extdual (traceFrequencyRow F A x) = extdual (traceFrequencyRow F A y) :=
      rowExteriorFactor_congr F A S DR DC hfreq
    change fourier F A Φ x = _ * extdual (traceFrequencyRow F A y)
    rw [← hex, divisionZetaTraceCoordinate F A]
    have ht : (fun r => Φ ((rowCoordinates F A).symm r)) = rowTest := by
      ext r
      simp [Φ, Function.comp_def]
    rw [ht]
    have hfourier := restrictedTensorFourier F (standardGlobalAdditiveCharacter F)
      (standardGlobalAdditiveCharacter_diagonal F) S (standardGlobalAdditiveSupport_spec F hS)
      (fun _ => 1) (fun v => standardGlobalAdditiveCharacter_isRealComponent F v.1 v.2)
      (fun _ => 1) (fun v => standardGlobalAdditiveCharacter_isComplexComponent F v.1 v.2)
      (standardFiniteAdditiveComponent F) (isCanonicalFiniteAdditiveComponent_standardFiniteAdditiveComponent F)
      (fun p => Correspondence.localSelfDualHaar _ (standardFiniteAdditiveComponent F p))
      (fun p => Correspondence.isSelfDual_localSelfDualHaar _ (standardFiniteAdditiveComponent F p))
      d ΦR ΦC (extendFiniteRowTests F d S tests)
    rw [show rowTest = restrictedTensor F d S ΦR ΦC (extendFiniteRowTests F d S tests) from rfl, hfourier]
    simp only [extendFiniteRowTests_apply, tests, simpleFourier_eq_padicRowFourier]
    by_cases h : traceFrequencyRow F A x ∈ integralOutside F d S
    · simp only [Set.indicator_of_mem h, extdual, rowExteriorFactor, DR, DC, hd]
      ring
    · simp [Set.indicator_of_notMem h, extdual, rowExteriorFactor]

end Langlands.Automorphic.DivisionZeta
