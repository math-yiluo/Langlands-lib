import Langlands.Automorphic.DivisionZetaFiniteBlock
import Langlands.Global.Factors.DivisionZetaShiftedComparison

/-! # Comparison of the two global equations with factorized tests and coefficients -/

noncomputable section

open CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionZeta

open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis Langlands.RankinSelberg
open Langlands.Global.FunctionalEquationComparison Langlands.TraceFormula

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Nontrivial A] [Algebra F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "Ad" => AdelicGroupPoints F G
local notation "L₂" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation "D" p:max => CompletionPadic.topologicalData p
local notation "B" p:max => FiniteCompletion F p ⊗[F] A
local notation "Gp" p:max => PlaceGroupPoints F G (Sum.inr p)
local notation "n" => reducedDegree F A
local notation "δ" => simpleZetaShift n

private local instance algebraTop (p : FinitePlace F) : TopologicalSpace (B p) :=
  moduleTopology (FiniteCompletion F p) (B p)
private local instance finiteAlgebraBorel (p : FinitePlace F) : MeasurableSpace (B p) := placeBorel p

variable (S : Finset (FinitePlace F))

local notation "sel" => finitePlaceSelection F S
local notation "C" => finiteFactorComplement F G sel

set_option maxHeartbeats 2600000 in
/-- Given the two global test and coefficient factorizations over the same finite block,
the reflected analytic equations give equality of the two products of local zeta quotients.
Only one of the global direct continuations needs a specified nonzero analytic value. -/
theorem divisionZetaFactorizedComparison
    (hFE : DivisionGlobalZetaFunctionalEquationStatement)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (hG : IsConnectedReductive G)
    (T : Fin 2 → Submodule ℂ L₂)
    (hT : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T i))
    (x y : ∀ i, T i) (Φ : Fin 2 → AdelicAlgebra F A → ℂ)
    (hΦ : ∀ i, IsSchwartzBruhat F A (Φ i))
    (localAddMeasure : ∀ p : S, Measure (B p.val)) [∀ p, (localAddMeasure p).IsAddHaarMeasure]
    (ψ : ∀ p : S, UnitaryAdditiveCharacter (FiniteCompletion F p.val))
    (φ f : Fin 2 → ∀ p : S, B p.val → ℂ) (R Rd : Fin 2 → S → RatFunc ℂ)
    (a ad b : C → ℂ)
    (hR : ∀ i p, R i p ≠ 0 ∧
      HasShiftedSimpleZetaValue (D p.val).residueCardinality (D p.val).normalizedAbs n
        (localAddMeasure p) (φ i p) (f i p) (R i p) ∧
      HasShiftedSimpleZetaValue (D p.val).residueCardinality (D p.val).normalizedAbs n
        (localAddMeasure p) (simpleFourier (ψ p) n (localAddMeasure p) (φ i p)) (fun v => f i p (Ring.inverse v)) (Rd i p))
    (hzero : ∀ i p v, ¬IsUnit v → f i p v = 0)
    (hDzero : ∀ i p v, ¬IsUnit v → f i p (Ring.inverse v) = 0)
    (hpoint : ∀ i (z : ∀ p : S, Gp p.val) (k : C),
      let g := insertFiniteFactors F G sel z * k.val
      let u := (adelicUnitEquiv F A g).val
      Φ i u = (∏ p, φ i p (finiteUnitChart F A p.val (z p)).val) * a k ∧
      fourier F A (Φ i) u =
        (∏ p, simpleFourier (ψ p) n (localAddMeasure p) (φ i p) (finiteUnitChart F A p.val (z p)).val) * ad k ∧
      coefficient F A hG (x i : L₂) (y i : L₂) g =
        (∏ p, f i p (finiteUnitChart F A p.val (z p)).val) * b k ∧
      coefficient F A hG (x i : L₂) (y i : L₂) g⁻¹ =
        (∏ p, f i p (Ring.inverse (finiteUnitChart F A p.val (z p)).val)) * b k⁻¹)
    (hnon : ∀ Z : ℂ → ℂ, IsZetaContinuation F A (Φ 0)
      (coefficient F A hG (x 0 : L₂) (y 0 : L₂)) Z → ∃ z, AnalyticAt ℂ Z z ∧ Z z ≠ 0) :
    ∀ᶠ t : ℝ in atTop,
      (∏ p : S, (Rd 0 p).eval (RingHom.id ℂ) (spectralPoint (D p.val).residueCardinality (1 - (t : ℂ))) /
        (R 0 p).eval (RingHom.id ℂ) (spectralPoint (D p.val).residueCardinality t)) =
      ∏ p : S, (Rd 1 p).eval (RingHom.id ℂ) (spectralPoint (D p.val).residueCardinality (1 - (t : ℂ))) /
        (R 1 p).eval (RingHom.id ℂ) (spectralPoint (D p.val).residueCardinality t) := by
  let g (i : Fin 2) := coefficient F A hG (x i : L₂) (y i : L₂)
  let gd (i : Fin 2) (u : Ad) := g i u⁻¹
  have hglobal (i : Fin 2) :
      ∃ Z Zd : ℂ → ℂ, IsZetaContinuation F A (Φ i) (g i) Z ∧
        IsZetaContinuation F A (fourier F A (Φ i)) (gd i) Zd ∧
        MeromorphicEq Z (fun s => Zd ((n : ℂ) - s)) :=
    hFE F A hdiv (T i) (hT i) (x i) (y i) (Φ i) (hΦ i)
  choose Z Zd hZ hZd href using hglobal
  obtain ⟨complementHaar, _, hfac⟩ := divisionZetaFiniteBlock F A S localAddMeasure
  let I (i : Fin 2) (p : S) (s : ℂ) :=
    simpleZetaIntegral (D p.val).normalizedAbs n (localAddMeasure p) (φ i p) (f i p) (s + δ)
  let Id (i : Fin 2) (p : S) (s : ℂ) :=
    simpleZetaIntegral (D p.val).normalizedAbs n (localAddMeasure p) (simpleFourier (ψ p) n (localAddMeasure p) (φ i p))
      (fun v => f i p (Ring.inverse v)) (s + δ)
  let E (s : ℂ) := ∫ k, a k * b k * (reducedNormAbs F A k.val : ℂ) ^ (s + δ) ∂complementHaar
  let Ed (s : ℂ) := ∫ k, ad k * b k⁻¹ * (reducedNormAbs F A k.val : ℂ) ^ (s + δ) ∂complementHaar
  let σ : ℝ := (n : ℝ) - (δ).re
  have hright (s : ℂ) (hs : σ < s.re) : (n : ℝ) < (s + δ).re := by
    rw [Complex.add_re]
    change (n : ℝ) - (δ).re < s.re at hs
    linarith
  have he (i : Fin 2) (s : ℂ) (hs : σ < s.re) : Z i (s + δ) = E s * ∏ p : S, I i p s := by
    rw [((hZ i).2.2 _ (hright s hs)).2]
    exact ((hfac (Φ i) (g i) (φ i) (f i) a b (hzero i)
      (fun z k => (hpoint i z k).1) (fun z k => (hpoint i z k).2.2.1) (s + δ)).1).trans
      (mul_comm _ _)
  have hed (i : Fin 2) (s : ℂ) (hs : σ < s.re) : Zd i (s + δ) = Ed s * ∏ p : S, Id i p s := by
    rw [((hZd i).2.2 _ (hright s hs)).2]
    exact ((hfac (fourier F A (Φ i)) (gd i) (fun p => simpleFourier (ψ p) n (localAddMeasure p) (φ i p))
      (fun p v => f i p (Ring.inverse v)) ad (fun k => b k⁻¹) (hDzero i)
      (fun z k => (hpoint i z k).2.1) (fun z k => (hpoint i z k).2.2.2) (s + δ)).1).trans
      (mul_comm _ _)
  exact divisionZetaShiftedComparison n Finset.univ (fun p : S => (D p.val).residueCardinality)
    (R 0) (Rd 0) (R 1) (Rd 1) (Z 0) (Zd 0) (Z 1) (Zd 1) E Ed
    (I 0) (Id 0) (I 1) (Id 1) σ
    (fun p _ => (D p.val).residueCardinality_gt_one)
    (fun p _ => ⟨(hR 0 p).1, (hR 1 p).1⟩)
    (hZ 0).1 (hZd 0).1 (hZ 1).1 (hZd 1).1 (hnon (Z 0) (hZ 0))
    (fun p _ => (hR 0 p).2.1.2) (fun p _ => (hR 0 p).2.2.2)
    (fun p _ => (hR 1 p).2.1.2) (fun p _ => (hR 1 p).2.2.2)
    (fun s hs => ⟨he 0 s hs, he 1 s hs⟩) (fun s hs => ⟨hed 0 s hs, hed 1 s hs⟩)
    (href 0) (href 1)


set_option maxHeartbeats 2600000 in
/-- Two factorizable instances of the global division-algebra zeta equation over one finite
block `S`, with a common complementary test, a common complementary coefficient and common
local additive Haar measures and characters, have equal products over `S` of the local
quotients of their shifted rational continuations at all sufficiently large real parameters.
The global functional equation is a hypothesis, and only the first direct continuation needs
a nonzero analytic value. -/
def DivisionZetaFactorizedComparisonStatement : Prop :=
  DivisionGlobalZetaFunctionalEquationStatement →
  (∀ a : A, a ≠ 0 → IsUnit a) →
  ∀ (hG : IsConnectedReductive G) (T : Fin 2 → Submodule ℂ L₂),
    (∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) (T i)) →
    ∀ (x y : ∀ i, T i) (Φ : Fin 2 → AdelicAlgebra F A → ℂ),
    (∀ i, IsSchwartzBruhat F A (Φ i)) →
    ∀ (localAddMeasure : ∀ p : S, Measure (B p.val)) [∀ p, (localAddMeasure p).IsAddHaarMeasure]
      (ψ : ∀ p : S, UnitaryAdditiveCharacter (FiniteCompletion F p.val))
      (φ f : Fin 2 → ∀ p : S, B p.val → ℂ) (R Rd : Fin 2 → S → RatFunc ℂ)
      (a ad b : C → ℂ),
    (∀ i p, R i p ≠ 0 ∧
      HasShiftedSimpleZetaValue (D p.val).residueCardinality (D p.val).normalizedAbs n
        (localAddMeasure p) (φ i p) (f i p) (R i p) ∧
      HasShiftedSimpleZetaValue (D p.val).residueCardinality (D p.val).normalizedAbs n
        (localAddMeasure p) (simpleFourier (ψ p) n (localAddMeasure p) (φ i p))
        (fun v => f i p (Ring.inverse v)) (Rd i p)) →
    (∀ i p v, ¬IsUnit v → f i p v = 0) →
    (∀ i p v, ¬IsUnit v → f i p (Ring.inverse v) = 0) →
    (∀ i (z : ∀ p : S, Gp p.val) (k : C),
      let g := insertFiniteFactors F G sel z * k.val
      let u := (adelicUnitEquiv F A g).val
      Φ i u = (∏ p, φ i p (finiteUnitChart F A p.val (z p)).val) * a k ∧
      fourier F A (Φ i) u =
        (∏ p, simpleFourier (ψ p) n (localAddMeasure p) (φ i p)
          (finiteUnitChart F A p.val (z p)).val) * ad k ∧
      coefficient F A hG (x i : L₂) (y i : L₂) g =
        (∏ p, f i p (finiteUnitChart F A p.val (z p)).val) * b k ∧
      coefficient F A hG (x i : L₂) (y i : L₂) g⁻¹ =
        (∏ p, f i p (Ring.inverse (finiteUnitChart F A p.val (z p)).val)) * b k⁻¹) →
    (∀ Z : ℂ → ℂ, IsZetaContinuation F A (Φ 0)
      (coefficient F A hG (x 0 : L₂) (y 0 : L₂)) Z → ∃ z, AnalyticAt ℂ Z z ∧ Z z ≠ 0) →
    ∀ᶠ t : ℝ in atTop,
      (∏ p : S, (Rd 0 p).eval (RingHom.id ℂ)
          (spectralPoint (D p.val).residueCardinality (1 - (t : ℂ))) /
        (R 0 p).eval (RingHom.id ℂ) (spectralPoint (D p.val).residueCardinality t)) =
      ∏ p : S, (Rd 1 p).eval (RingHom.id ℂ)
          (spectralPoint (D p.val).residueCardinality (1 - (t : ℂ))) /
        (R 1 p).eval (RingHom.id ℂ) (spectralPoint (D p.val).residueCardinality t)

set_option maxHeartbeats 2600000 in
/-- The registered form of `divisionZetaFactorizedComparison`. -/
theorem divisionZetaFactorizedComparisonStatement_holds :
    DivisionZetaFactorizedComparisonStatement F A S := by
  intro hFE hdiv hG T hT x y Φ hΦ localAddMeasure _ ψ φ f R Rd a ad b hR hzero hDzero hpoint hnon
  exact divisionZetaFactorizedComparison F A S hFE hdiv hG T hT x y Φ hΦ localAddMeasure ψ φ f
    R Rd a ad b hR hzero hDzero hpoint hnon

end Langlands.Automorphic.DivisionZeta
