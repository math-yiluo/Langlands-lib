import Langlands.Automorphic.DivisionZetaFiniteDirectTest
import Langlands.Automorphic.DivisionZetaGlobalNonzero
import Langlands.TraceFormula.AdelicFiniteBlockCoefficients

/-! # Nonvanishing for the chosen direct product of local tests -/

noncomputable section

open CategoryTheory NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RankinSelbergGlobal Langlands.Global.RankinSelbergGlobal.EqualSchwartzTensor
open Langlands.GroupScheme Langlands.TraceFormula Langlands.HarmonicAnalysis

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "Ad" => AdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "P" => Langlands.Global.FinitePlace F
local notation "K" p:max => FiniteCompletion F p
local notation "B" p:max => FiniteCompletion F p ⊗[F] A
local notation "Gp" p:max => PlaceGroupPoints F G (Sum.inr p)
local notation "d" => Module.finrank F A
local notation "RP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

private local instance algebraTop (p : P) : TopologicalSpace (B p) := moduleTopology (K p) (B p)
private local instance : MeasurableSpace Gf := borel _
private local instance : BorelSpace Gf := ⟨rfl⟩

set_option maxHeartbeats 2600000 in
/-- Every supplied continuation of the direct zeta integral of the assembled global test is
analytic and nonzero at some point when the selected supports lie in the norm-one levels and
the common archimedean test is localized in the positive-real locus of its coefficient. The
continuation is a hypothesis, not a conclusion. -/
theorem divisionZetaDirectTestNonzero
    (S : Finset P) (r : ℕ)
    (t : ∀ p : P, p ∉ S → B p ≃ₐ[K p] Matrix (Fin (r + 1)) (Fin (r + 1)) (K p))
    (U : ∀ p : P, OpenSubgroup (Gp p)) (hUc : ∀ p, IsCompact (U p : Set (Gp p)))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hev : ∀ a : Ad, ∀ᶠ p : P in cofinite, atPlace F G (.inr p) a ∈ U p)
    (hU : ∀ p (hp : p ∉ S), U p = FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r (t p hp))
    (ht : ∀ p (hp : p ∉ S) (x : B p), t p hp x ∈ (p.adicCompletionIntegers F).matrix ↔
      ∀ j, ((Module.finBasis F A).baseChange (K p)).repr x j ∈ p.adicCompletionIntegers F)
    (C : ∀ p : S, Set (B p.val)) (φ : ∀ p : S, SchwartzBruhat (B p.val))
    (hC : ∀ p, IsCompact (C p) ∧ IsOpen (C p) ∧ 1 ∈ C p ∧ (∀ x ∈ C p, IsUnit x))
    (hφ : ∀ p, (φ p : B p.val → ℂ) = (C p).indicator (fun _ => 1))
    (ΦR : RP → SchwartzMap (Fin d → ℝ) ℂ) (ΦC : CP → SchwartzMap (Fin d → ℂ) ℂ)
    (α : G∞ → ℂ) (c : ∀ p : P, Gp p → ℂ)
    (hc : ∀ p ∉ S, ∀ g ∈ U p, c p g = 1)
    (hcn : ∀ p : S, ∀ g : Gp p.val, finiteZetaLocalValue F A p.val g ∈ C p →
      c p.val g = 1 ∧ finiteReducedNormAbs F A p.val g = 1)
    (hα : Continuous α) (hα₁ : α 1 = 1)
    (hTest₁ : infiniteZetaTestProduct F A ΦR ΦC 1 = 1)
    (hTest : ∀ a, ∃ t : ℝ, 0 ≤ t ∧ infiniteZetaTestProduct F A ΦR ΦC a = (t : ℂ))
    (hTestpos : ∀ a, infiniteZetaTestProduct F A ΦR ΦC a ≠ 0 → 0 < (α a).re)
    (Φ : AdelicAlgebra F A → ℂ) (f : Ad → ℂ) (hf : Continuous f)
    (hΦ : Φ = restrictedTensor F d S ΦR ΦC
      (extendFiniteRowTests F d S fun p => finiteZetaRowTest F A p.val (φ p)) ∘ rowCoordinates F A)
    (hF : ∀ a, f a = adelicCoefficientProduct F G c α a)
    (Z : ℂ → ℂ) (hZ : IsZetaContinuation F A Φ f Z) :
    ∃ z, AnalyticAt ℂ Z z ∧ Z z ≠ 0 := by
  let L (p : S) := finiteZetaLocalValue F A p.val ⁻¹' C p
  have hL (p : S) : IsOpen (L p) ∧ IsCompact (L p) ∧ 1 ∈ L p := by
    have hLc := isCompact_finiteZetaLocalValue_preimage F A p.val (C p) (hC p).1 (hC p).2.2.2
    have hLo := (hC p).2.1.preimage (finiteZetaLocalValue_openEmbedding F A p.val).continuous
    exact ⟨hLo, hLc, show finiteZetaLocalValue F A p.val 1 ∈ C p by
      simpa only [finiteZetaLocalValue, map_one, Units.val_one] using (hC p).2.2.1⟩
  have hLn (p : S) (g : Gp p.val) (hg : g ∈ L p) : finiteReducedNormAbs F A p.val g = 1 :=
    (hcn p g hg).2
  let T := finiteZetaTestLocus F A S r t L
  let W := finiteZetaUnitLocus F A S L U
  let β := infiniteZetaTestProduct F A ΦR ΦC
  let a (x : G∞) := β x * α x
  let ffin (y : Gf) := f (ofFinite F G y)
  let b := T.indicator ffin
  obtain ⟨hWo, hWc, hW₁⟩ := finiteZetaUnitLocus_properties F A S L U hUc hint hev hL
  have hb₁ (y : Gf) (hy : y ∈ W) : ffin y = 1 := by
    change f (ofFinite F G y) = 1
    rw [hF, adelicCoefficientProduct, infinite_ofFinite, hα₁, mul_one]
    apply finprod_eq_one_of_forall_eq_one
    intro p
    by_cases hp : p ∈ S
    · exact (hcn ⟨p, hp⟩ _ (hy.1 ⟨p, hp⟩)).1
    · exact hc p hp _ (hy.2 p hp)
  obtain ⟨hbound, hlevel⟩ := finiteZetaTestLocus_coefficient F A S r t L U hU hLn ffin hb₁
  have hb : Measurable b :=
    ((hf.comp (ofFinite F G).continuous).measurable).indicator
      (measurableSet_finiteZetaTestLocus F A S r t L (fun p => (hL p).2.1.isClosed))
  have hpl (x : G∞) (y : Gf) (p : P) :
      atPlace F G (.inr p) (pair F G x y) = atPlace F G (.inr p) (ofFinite F G y) := by
    change atFinitePlace F G p (pair F G x y) = atFinitePlace F G p (ofFinite F G y)
    rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_pair, finite_ofFinite]
  have hpair (x : G∞) (y : Gf) : f (pair F G x y) = α x * ffin y := by
    simp only [ffin, hF, adelicCoefficientProduct, infinite_pair, infinite_ofFinite, hα₁, mul_one]
    rw [mul_comm]
    exact congrArg (α x * ·) (finprod_congr fun p => congrArg (c p) (hpl x y p))
  have hproduct (x : G∞) (y : Gf) :
      Φ (adelicUnitEquiv F A (pair F G x y)).val * f (pair F G x y) = a x * b y := by
    rw [hΦ, Function.comp_apply,
      restrictedTensor_directZetaProduct F A S r t L ΦR ΦC C φ (fun _ => rfl) hφ ht,
      hpair, infinite_pair, finite_pair]
    change (β x * T.indicator (fun _ => 1) y) * (α x * ffin y) = _
    by_cases hy : y ∈ T
    · simp only [a, b, Set.indicator_of_mem hy, mul_one]
      ring
    · simp only [a, b, Set.indicator_of_notMem hy, mul_zero, zero_mul]
  have ha : Continuous a := (continuous_infiniteZetaTestProduct F A ΦR ΦC).mul hα
  have ha₁ : 0 < (a 1).re := by simp [a, β, hTest₁, hα₁]
  have hap (x : G∞) : 0 ≤ (a x).re := by
    by_cases h : β x = 0
    · simp [a, h]
    · obtain ⟨u, hu, he⟩ := hTest x
      have hx := hTestpos x h
      change 0 ≤ (infiniteZetaTestProduct F A ΦR ΦC x * α x).re
      rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hu hx.le
  exact divisionZetaGlobalNonzero F A Φ f Z hZ a b ha hap ha₁ hb hproduct hbound W hWo hWc hW₁ hlevel


set_option maxHeartbeats 2600000 in
/-- For a restricted tensor test whose finite factors at `S` are indicators of compact open
sets of units of norm one, with integral lattices elsewhere, and a coefficient that is a
product of local coefficients equal to one near these supports times a continuous
archimedean coefficient, every supplied continuation `Z` of the direct zeta integral in the
sense of `IsZetaContinuation` is analytic and nonzero at some point, provided the archimedean
test is nonnegative, equal to one at the identity and supported where the archimedean
coefficient has positive real part. The existence of `Z` is a hypothesis, not a conclusion. -/
def DivisionZetaDirectTestNonzeroStatement : Prop :=
  ∀ (S : Finset P) (r : ℕ)
    (t : ∀ p : P, p ∉ S → B p ≃ₐ[K p] Matrix (Fin (r + 1)) (Fin (r + 1)) (K p))
    (U : ∀ p : P, OpenSubgroup (Gp p)),
    (∀ p, IsCompact (U p : Set (Gp p))) →
    IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup) →
    (∀ a : Ad, ∀ᶠ p : P in cofinite, atPlace F G (.inr p) a ∈ U p) →
    (∀ p (hp : p ∉ S),
      U p = FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r (t p hp)) →
    (∀ p (hp : p ∉ S) (x : B p), t p hp x ∈ (p.adicCompletionIntegers F).matrix ↔
      ∀ j, ((Module.finBasis F A).baseChange (K p)).repr x j ∈ p.adicCompletionIntegers F) →
    ∀ (C : ∀ p : S, Set (B p.val)) (φ : ∀ p : S, SchwartzBruhat (B p.val)),
    (∀ p, IsCompact (C p) ∧ IsOpen (C p) ∧ 1 ∈ C p ∧ (∀ x ∈ C p, IsUnit x)) →
    (∀ p, (φ p : B p.val → ℂ) = (C p).indicator (fun _ => 1)) →
    ∀ (ΦR : RP → SchwartzMap (Fin d → ℝ) ℂ) (ΦC : CP → SchwartzMap (Fin d → ℂ) ℂ)
      (α : G∞ → ℂ) (c : ∀ p : P, Gp p → ℂ),
    (∀ p ∉ S, ∀ g ∈ U p, c p g = 1) →
    (∀ p : S, ∀ g : Gp p.val, finiteZetaLocalValue F A p.val g ∈ C p →
      c p.val g = 1 ∧ finiteReducedNormAbs F A p.val g = 1) →
    Continuous α → α 1 = 1 →
    infiniteZetaTestProduct F A ΦR ΦC 1 = 1 →
    (∀ a, ∃ t : ℝ, 0 ≤ t ∧ infiniteZetaTestProduct F A ΦR ΦC a = (t : ℂ)) →
    (∀ a, infiniteZetaTestProduct F A ΦR ΦC a ≠ 0 → 0 < (α a).re) →
    ∀ (Φ : AdelicAlgebra F A → ℂ) (f : Ad → ℂ), Continuous f →
    Φ = restrictedTensor F d S ΦR ΦC
      (extendFiniteRowTests F d S fun p => finiteZetaRowTest F A p.val (φ p)) ∘
        rowCoordinates F A →
    (∀ a, f a = adelicCoefficientProduct F G c α a) →
    ∀ Z : ℂ → ℂ, IsZetaContinuation F A Φ f Z → ∃ z, AnalyticAt ℂ Z z ∧ Z z ≠ 0

set_option maxHeartbeats 2600000 in
/-- The registered form of `divisionZetaDirectTestNonzero`. -/
theorem divisionZetaDirectTestNonzeroStatement_holds : DivisionZetaDirectTestNonzeroStatement F A := by
  intro S r t U hUc hint hev hU ht C φ hC hφ ΦR ΦC α c hc hcn hα hα₁ hTest₁ hTest hTestpos
    Φ f hf hΦ hF Z hZ
  exact divisionZetaDirectTestNonzero F A S r t U hUc hint hev hU ht C φ hC hφ ΦR ΦC α c hc hcn
    hα hα₁ hTest₁ hTest hTestpos Φ f hf hΦ hF Z hZ

end Langlands.Automorphic.DivisionZeta
