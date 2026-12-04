import Langlands.Automorphic.DivisionZetaArchTest
import Langlands.Automorphic.DivisionZetaFiniteTailNorm
import Langlands.Automorphic.DivisionZetaLocalFourier
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.TraceFormula.RestrictedTensor.AlmostUnramified

/-! # The finite support and norm-one part of a restricted direct zeta test -/

noncomputable section

open CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RankinSelbergGlobal Langlands.Global.RankinSelbergGlobal.EqualSchwartzTensor
open Langlands.GroupScheme Langlands.TraceFormula.RestrictedTensor Langlands.HarmonicAnalysis

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "Ad" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "P" => FinitePlace F
local notation "K" p:max => FiniteCompletion F p
local notation "B" p:max => FiniteCompletion F p ⊗[F] A
local notation "Gp" p:max => PlaceGroupPoints F G (Sum.inr p)
local notation "d" => Module.finrank F A
local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

private local instance algebraTop (p : P) : TopologicalSpace (B p) := moduleTopology (K p) (B p)

/-- The value of a local finite group point in the scalar-extended algebra. -/
abbrev finiteZetaLocalValue (p : P) (g : Gp p) : B p :=
  (FiniteAlgebraAdelicCoordinates.localUnits (Module.finBasis F A) p g).val

/-- The local value map identifies the group with the open unit locus in the local algebra. -/
theorem finiteZetaLocalValue_openEmbedding (p : P) :
    IsOpenEmbedding (finiteZetaLocalValue F A p) := by
  let : IsModuleTopology (K p) (B p) := ⟨rfl⟩
  let c := FiniteAlgebraUnits.PlaceChart.placeChart A p (AlgEquiv.refl : B p ≃ₐ[K p] B p)
  let : ValuativeRel (K p) := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField (K p) := (CompletionPadic.topologicalData p).localField
  exact (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := K p) (A := B p)).comp
    c.toHomeomorph.isOpenEmbedding

/-- The preimage of a compact set of local units is compact in the group. -/
theorem isCompact_finiteZetaLocalValue_preimage (p : P) (L : Set (B p))
    (hL : IsCompact L) (hunit : ∀ x ∈ L, IsUnit x) :
    IsCompact (finiteZetaLocalValue F A p ⁻¹' L) := by
  apply (finiteZetaLocalValue_openEmbedding F A p).isInducing.isCompact_preimage' hL
  intro x hx
  let u := (hunit x hx).unit
  let e := FiniteAlgebraAdelicCoordinates.localUnits (Module.finBasis F A) p
  refine ⟨e.symm u, ?_⟩
  change (e (e.symm u)).val = x
  rw [e.apply_symm_apply]
  exact (hunit x hx).unit_spec

variable (S : Finset (FinitePlace F)) (r : ℕ)
  (t : ∀ p : FinitePlace F, p ∉ S →
    (FiniteCompletion F p ⊗[F] A) ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))
  (L : ∀ p : S, Set (PlaceGroupPoints F
    (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (Sum.inr p.val)))

local notation "g" p:max b:max => atPlace F G (Sum.inr p) (ofFinite F G b)

/-- The finite direct test uses its selected compact supports and the integral matrix
lattices at all remaining finite places. -/
def finiteZetaTestLocus : Set Gf :=
  {y | (∀ p : S, g p.val y ∈ L p) ∧
    ∀ p (hp : p ∉ S), t p hp (finiteZetaLocalValue F A p (g p y)) ∈
      (p.adicCompletionIntegers F).matrix}

/-- The part of the finite test support where all local points are integral units outside
the finite block. -/
def finiteZetaUnitLocus (U : ∀ p : P, OpenSubgroup (Gp p)) : Set Gf :=
  {y | (∀ p : S, g p.val y ∈ L p) ∧ ∀ p ∉ S, g p y ∈ U p}

private local instance : MeasurableSpace Gf := borel _
private local instance : BorelSpace Gf := ⟨rfl⟩

/-- The support predicate of the finite direct test is measurable. -/
theorem measurableSet_finiteZetaTestLocus (hL : ∀ p, IsClosed (L p)) :
    MeasurableSet (finiteZetaTestLocus F A S r t L) := by
  apply IsClosed.measurableSet
  simp only [finiteZetaTestLocus, Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun p => (hL p).preimage
      ((atPlace F G (.inr p.val)).continuous.comp (ofFinite F G).continuous)
  · refine isClosed_iInter fun p => isClosed_iInter fun hp => ?_
    let m := FiniteAlgebraUnits.PlaceChart.matrixChart A p r (t p hp)
    have hC : IsClosed {m : Matrix (Fin (r + 1)) (Fin (r + 1)) (K p) |
        ∀ i j, m i j ∈ p.adicCompletionIntegers F} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        (Valued.isClosed_valuationSubring (K p)).preimage (continuous_apply j |>.comp (continuous_apply i))
    exact hC.preimage (Units.continuous_val.comp
      (m.continuous.comp ((atPlace F G (.inr p)).continuous.comp (ofFinite F G).continuous)))

/-- The finite unit locus is compact open and contains the identity for compact open
selected sets containing the identity and a uniformly integral compact tail. -/
theorem finiteZetaUnitLocus_properties
    (U : ∀ p : P, OpenSubgroup (Gp p)) (hUc : ∀ p, IsCompact (U p : Set (Gp p)))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hev : ∀ a : Ad, ∀ᶠ p : P in cofinite, atPlace F G (.inr p) a ∈ U p)
    (hL : ∀ p, IsOpen (L p) ∧ IsCompact (L p) ∧ 1 ∈ L p) :
    let C := finiteZetaUnitLocus F A S L U
    IsOpen C ∧ IsCompact C ∧ 1 ∈ C := by
  classical
  let C := finiteZetaUnitLocus F A S L U
  have ho : IsOpen C := by
    have hsel : IsOpen {a : Ad | ∀ p : S, atPlace F G (.inr p.val) a ∈ L p} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun p => (hL p).1.preimage (atPlace F G (.inr p.val)).continuous
    exact (hsel.inter (isOpen_tail U hev S)).preimage (ofFinite F G).continuous
  have hC : IsCompact C := by
    let M (p : P) : Set (Gp p) := if hp : p ∈ S then L ⟨p, hp⟩ else Set.univ
    have hM : ∀ p ∈ S, IsCompact (M p) := fun p hp => by
      simpa only [M, dite_eq_left hp] using (hL ⟨p, hp⟩).2.1
    have hbox := isCompact_box U hUc hint S
      (isCompact_singleton (x := (1 : InfiniteAdelicGroupPoints F G))) hM
    have he : finite F G ''
        {a | infinite F G a ∈ ({1} : Set (InfiniteAdelicGroupPoints F G)) ∧
          (∀ p ∈ S, atPlace F G (.inr p) a ∈ M p) ∧
          ∀ p ∉ S, atPlace F G (.inr p) a ∈ U p} = C := by
      ext y
      constructor
      · rintro ⟨a, ⟨_, haS, haoff⟩, rfl⟩
        have heval (p : P) : g p (finite F G a) = atPlace F G (.inr p) a := by
          change atFinitePlace F G p (ofFinite F G (finite F G a)) = atFinitePlace F G p a
          rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_ofFinite]
        refine ⟨fun p => ?_, fun p hp => ?_⟩
        · rw [heval]
          simpa only [M, dite_eq_left p.property] using haS p.val p.property
        · rw [heval]
          exact haoff p hp
      · intro hy
        refine ⟨ofFinite F G y, ⟨by simp, ?_, hy.2⟩, finite_ofFinite F G y⟩
        intro p hp
        simpa only [M, dite_eq_left hp] using hy.1 ⟨p, hp⟩
    rw [← he]
    exact hbox.image (finite F G).continuous
  refine ⟨ho, hC, ⟨fun p => by simpa only [map_one] using (hL p).2.2, fun p _ => ?_⟩⟩
  change g p (1 : Gf) ∈ (U p : Set (Gp p))
  rw [map_one, map_one]
  exact (U p).one_mem

variable [Algebra.IsCentral F A] [IsSimpleRing A]

set_option maxHeartbeats 1600000 in
/-- The compact unit locus is exactly the norm-one part of the finite direct test.
Throughout the finite test support the norm is bounded by one. -/
theorem finiteZetaTestLocus_norm (U : ∀ p : P, OpenSubgroup (Gp p))
    (hU : ∀ p (hp : p ∉ S), U p = FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r (t p hp))
    (hL : ∀ p : S, ∀ u ∈ L p, finiteReducedNormAbs F A p.val u = 1) (y : Gf) :
    (y ∈ finiteZetaTestLocus F A S r t L → reducedNormAbs F A (ofFinite F G y) ≤ 1) ∧
    (y ∈ finiteZetaUnitLocus F A S L U ↔
      y ∈ finiteZetaTestLocus F A S r t L ∧ reducedNormAbs F A (ofFinite F G y) = 1) := by
  classical
  have hloc (hy : y ∈ finiteZetaTestLocus F A S r t L) (p : P) :
      finiteReducedNormAbs F A p (g p y) ≤ 1 := by
    by_cases hp : p ∈ S
    · exact (hL ⟨p, hp⟩ _ (hy.1 ⟨p, hp⟩)).le
    · exact (finiteReducedNormAbs_le_one_of_chartIntegral F A p r (t p hp) _ (hy.2 p hp)).1
  refine ⟨fun hy => (reducedNormAbs_ofFinite_le_one_iff_eq_one F A y (hloc hy)).1, ?_⟩
  constructor
  · intro hy
    have htest : y ∈ finiteZetaTestLocus F A S r t L := by
      refine ⟨hy.1, fun p hp => ?_⟩
      have h := hy.2 p hp
      rw [hU p hp] at h
      exact h.1
    refine ⟨htest, (reducedNormAbs_ofFinite_le_one_iff_eq_one F A y (hloc htest)).2.mpr ?_⟩
    intro p
    by_cases hp : p ∈ S
    · exact hL ⟨p, hp⟩ _ (hy.1 ⟨p, hp⟩)
    · apply (finiteReducedNormAbs_le_one_of_chartIntegral F A p r (t p hp) _ (htest.2 p hp)).2.mpr
      rw [← hU p hp]
      exact hy.2 p hp
  · rintro ⟨htest, hn⟩
    have he := (reducedNormAbs_ofFinite_le_one_iff_eq_one F A y (hloc htest)).2.mp hn
    refine ⟨htest.1, fun p hp => ?_⟩
    rw [hU p hp]
    exact (finiteReducedNormAbs_le_one_of_chartIntegral F A p r (t p hp) _ (htest.2 p hp)).2.mp (he p)

/-- Restricting the coefficient to the finite test locus gives an integrand supported at norm
at most one whose norm-one part is the indicator of the compact unit locus. -/
theorem finiteZetaTestLocus_coefficient (U : ∀ p : P, OpenSubgroup (Gp p))
    (hU : ∀ p (hp : p ∉ S), U p = FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r (t p hp))
    (hL : ∀ p : S, ∀ u ∈ L p, finiteReducedNormAbs F A p.val u = 1) (f : Gf → ℂ)
    (hf : ∀ y ∈ finiteZetaUnitLocus F A S L U, f y = 1) :
    let b := (finiteZetaTestLocus F A S r t L).indicator f
    (∀ y, b y ≠ 0 → reducedNormAbs F A (ofFinite F G y) ≤ 1) ∧
      {y | reducedNormAbs F A (ofFinite F G y) = 1}.indicator b =
        (finiteZetaUnitLocus F A S L U).indicator (fun _ => 1) := by
  let H := finiteZetaTestLocus F A S r t L
  let C := finiteZetaUnitLocus F A S L U
  refine ⟨fun y hy => (finiteZetaTestLocus_norm F A S r t L U hU hL y).1 ?_, ?_⟩
  · by_contra hyH
    exact hy (Set.indicator_of_notMem hyH _)
  · funext y
    have hc := (finiteZetaTestLocus_norm F A S r t L U hU hL y).2
    change {y | reducedNormAbs F A (ofFinite F G y) = 1}.indicator (H.indicator f) y =
      C.indicator (fun _ => (1 : ℂ)) y
    by_cases hT : y ∈ H <;> by_cases hw : reducedNormAbs F A (ofFinite F G y) = 1
    · have hC := hc.mpr ⟨hT, hw⟩
      rw [Set.indicator_of_mem (show y ∈ {y | reducedNormAbs F A (ofFinite F G y) = 1} from hw),
        Set.indicator_of_mem hT, Set.indicator_of_mem hC, hf y hC]
    · have hC : y ∉ C := fun z => hw (hc.mp z).2
      rw [Set.indicator_of_notMem (show y ∉ {y | reducedNormAbs F A (ofFinite F G y) = 1} from hw),
        Set.indicator_of_notMem hC]
    · have hC : y ∉ C := fun z => hT (hc.mp z).1
      simp [hT, hC]
    · have hC : y ∉ C := fun z => hT (hc.mp z).1
      simp [hT, hC]

omit [Algebra.IsCentral F A] in
set_option maxHeartbeats 1500000 in
/-- On group points the direct restricted tensor is the archimedean product times the
indicator of the finite direct test locus. The integral basis lattices agree with the
matrix orders in the supplied split charts. -/
theorem restrictedTensor_directZetaProduct
    (ΦR : RP → SchwartzMap (Fin d → ℝ) ℂ) (ΦC : CP → SchwartzMap (Fin d → ℂ) ℂ)
    (C : ∀ p : S, Set (B p.val)) (φ : ∀ p : S, SchwartzBruhat (B p.val))
    (hL : ∀ p : S, L p = finiteZetaLocalValue F A p.val ⁻¹' C p)
    (hφ : ∀ p : S, (φ p : B p.val → ℂ) = (C p).indicator (fun _ => 1))
    (ht : ∀ p (hp : p ∉ S) (x : B p), t p hp x ∈ (p.adicCompletionIntegers F).matrix ↔
      ∀ j, ((Module.finBasis F A).baseChange (K p)).repr x j ∈ p.adicCompletionIntegers F)
    (a : Ad) :
    restrictedTensor F d S ΦR ΦC
      (extendFiniteRowTests F d S fun p => finiteZetaRowTest F A p.val (φ p))
      (rowCoordinates F A (adelicUnitEquiv F A a).val) =
        infiniteZetaTestProduct F A ΦR ΦC (infinite F G a) *
          (finiteZetaTestLocus F A S r t L).indicator (fun _ => 1) (finite F G a) := by
  classical
  let X := rowCoordinates F A (adelicUnitEquiv F A a).val
  let y := finite F G a
  have hcoord (p : P) : localCoordinates F d p X =
      ((Module.finBasis F A).baseChange (K p)).equivFun (finiteZetaLocalValue F A p (g p y)) := by
    funext j
    change adeleProjection F (.inr p) (rowCoordinates F A (adelicUnitEquiv F A a).val 0 j) = _
    rw [adeleProjection_rowCoordinates, evalAlgebra_adelicUnitEquiv]
    have he : atPlace F G (.inr p) (ofFinite F G y) = atPlace F G (.inr p) a := by
      change atFinitePlace F G p (ofFinite F G (finite F G a)) = atFinitePlace F G p a
      rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_ofFinite]
    rw [he]
    rfl
  have hI : X ∈ integralOutside F d S ↔
      ∀ p (hp : p ∉ S), t p hp (finiteZetaLocalValue F A p (g p y)) ∈
        (p.adicCompletionIntegers F).matrix := by
    constructor <;> intro H p hp
    · apply (ht p hp _).mpr
      intro j
      have h := H p hp j
      rw [hcoord, Module.Basis.equivFun_apply] at h
      exact h
    · intro j
      rw [hcoord, Module.Basis.equivFun_apply]
      exact (ht p hp _).mp (H p hp) j
  have htest (p : S) :
      extendFiniteRowTests F d S (fun q => finiteZetaRowTest F A q.val (φ q)) p.val
        (localCoordinates F d p.val X) = (L p).indicator (fun _ => (1 : ℂ)) (g p.val y) := by
    rw [extendFiniteRowTests_apply, hcoord, ← finiteZetaRowChart_apply F A,
      finiteZetaRowTest_apply_chart, hφ, hL]
    rfl
  have hArch :
      archimedeanTensor F d ΦR ΦC (archimedeanCoordinates F d X) =
        infiniteZetaTestProduct F A ΦR ΦC (infinite F G a) := by
    rw [archimedeanTensor_apply, infiniteZetaTestProduct_eq_row F A]
    rfl
  rw [restrictedTensor]
  change (integralOutside F d S).indicator _ X =
    infiniteZetaTestProduct F A ΦR ΦC (infinite F G a) *
      (finiteZetaTestLocus F A S r t L).indicator (fun _ => 1) y
  by_cases hX : X ∈ integralOutside F d S
  · rw [Set.indicator_of_mem hX, hArch, ← Finset.prod_coe_sort]
    simp only [htest]
    by_cases hsel : ∀ p : S, g p.val y ∈ L p
    · have hY : y ∈ finiteZetaTestLocus F A S r t L := ⟨hsel, hI.mp hX⟩
      simp only [Set.indicator_of_mem hY, Set.indicator_of_mem (hsel _), Finset.prod_const_one]
    · obtain ⟨p, hp⟩ := not_forall.mp hsel
      have hY : y ∉ finiteZetaTestLocus F A S r t L := fun h => hp (h.1 p)
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (Set.indicator_of_notMem hp _),
        Set.indicator_of_notMem hY]
  · have hY : y ∉ finiteZetaTestLocus F A S r t L := fun h => hX (hI.mpr h.2)
    rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hY, mul_zero]

end Langlands.Automorphic.DivisionZeta
