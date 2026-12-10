import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples

/-! # Vanishing on nonregular rational orbits -/

noncomputable section

open NumberField MeasureTheory
open scoped TensorProduct
open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution

variable {q : ℕ} [Fact q.Prime]

set_option maxHeartbeats 800000 in
private theorem isRegularAtPlace_diagonal_iff
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q) n)
    (w : FinitePlacesAbove K (rationalPrimePlace q)) (γ : (σ).similitudes) :
    IsRegularAtPlace cq w ((σ).diagonalPoints (BaseField q) γ) ↔ IsRegularRational D γ := by
  let := D.finite
  let := D.central
  let := D.simple
  let a : A := (σ).underlyingUnit γ
  have hdim : reducedDegree K A = n := by
    change Nat.sqrt (Module.finrank K A) = n
    rw [D.dimension, pow_two, Nat.sqrt_eq]
  have heval :
      chartEquiv cq.charts ((1 : BaseField q) ⊗ₜ[ℚ] a) w =
        cq.charts w (1 ⊗ₜ[K] a) :=
    congrArg (cq.charts w) ((PlaceTensor.placeTensorEquiv_tmul (rationalPrimePlace q) A
      (1 : BaseField q) a w).trans (by rw [map_one]))
  let e := (cq.charts w).trans (Matrix.reindexAlgEquiv (w.1.adicCompletion K)
    (w.1.adicCompletion K) (finCongr hdim.symm))
  have hpoly : (reducedCharpoly K A a).map (algebraMap K (w.1.adicCompletion K)) =
      (cq.charts w (1 ⊗ₜ[K] a)).charpoly := by
    rw [reducedCharpoly_map_chart K A e]
    exact Matrix.charpoly_reindex _ _
  change (chartEquiv cq.charts ((1 : BaseField q) ⊗ₜ[ℚ] a) w).charpoly.Separable ↔
    (reducedCharpoly K A a).Separable
  rw [heval, ← hpoly, Polynomial.separable_map]

set_option maxHeartbeats 800000 in
private theorem isRegularAtPlace_conj_iff
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q) n)
    (w : FinitePlacesAbove K (rationalPrimePlace q))
    (x y : LocalPoints D.toSecondKindInvolution (rationalPrimePlace q)) :
    IsRegularAtPlace cq w (x⁻¹ * y * x) ↔ IsRegularAtPlace cq w y := by
  let coord : LocalPoints D.toSecondKindInvolution (rationalPrimePlace q) →*
      (Matrix (Fin n) (Fin n) (w.1.adicCompletion K))ˣ :=
    (Units.map (Pi.evalMonoidHom
      (fun v : FinitePlacesAbove K (rationalPrimePlace q) =>
        Matrix (Fin n) (Fin n) (v.1.adicCompletion K)) w)).comp (pointUnit cq.charts)
  have hcoord (z : LocalPoints D.toSecondKindInvolution (rationalPrimePlace q)) :
      (coord z).val = chartEquiv cq.charts (z.1.1 : BaseField q ⊗[ℚ] A) w := rfl
  unfold IsRegularAtPlace
  rw [← hcoord (x⁻¹ * y * x), ← hcoord y]
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj']

variable [Module.Finite ℚ A]

/-- Regular support of the away factor gives regular finite support for its product
with a local factor at a different prime. -/
theorem hasRegularFiniteSupportAt_split {p : ℕ} [Fact p.Prime] (hq : q ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q) n)
    (w : FinitePlacesAbove K (rationalPrimePlace q))
    (f : (σ).PrimeToPoints p → ℂ) (g : (σ).Points (BaseField p) → ℂ)
    (h : HasRegularAwaySupportAt D q hq cq w f) :
    HasRegularFiniteSupportAt D q cq w
      (fun x => f (localSplit p σ x).2 * g (localSplit p σ x).1) := by
  intro x hx
  have hfx : f (localSplit p σ x).2 ≠ 0 := fun hzero =>
    hx (by simp only [hzero, zero_mul])
  have hreg := h (localSplit p σ x).2 hfx
  rw [localSplit_apply, DefiniteForms.primeToLocalMap_finiteAdelicPointsSplit] at hreg
  exact hreg

/-- A finite test regular at one place gives zero orbital integral on each nonregular
rational class, for any real factor and quotient measure. -/
abbrev NonregularGeometricVanishingStatement : Prop :=
  ∀ (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q) n)
    (w : FinitePlacesAbove K (rationalPrimePlace q))
    (fInf : (σ).Points ℝ → ℂ) (φ : (σ).FiniteAdelicPoints → ℂ),
    HasRegularFiniteSupportAt D q cq w φ →
    ∀ (γ : (σ).similitudes) [MeasurableSpace (LeftQuotient (centralizer σ γ))]
      (ν : Measure (LeftQuotient (centralizer σ γ))),
      ¬ IsRegularRational D γ →
      orbitalIntegral (rationalPoint σ γ) ν (orbitTest σ fInf φ γ) = 0

theorem nonregularGeometricVanishing : NonregularGeometricVanishingStatement (q := q) D := by
  intro cq w fInf φ hsupport γ ms ν hγ
  have hz : twistedOrbitFunction (MonoidHom.id _) (rationalPoint σ γ) (orbitTest σ fInf φ γ) = 0 := by
    funext z
    induction z using Quotient.inductionOn with
    | h z =>
      change _ * φ (z.2⁻¹ * (σ).finiteAdelicDiagonal γ * z.2) = 0
      suffices hφ : φ (z.2⁻¹ * (σ).finiteAdelicDiagonal γ * z.2) = 0 by rw [hφ, mul_zero]
      by_contra hn
      have hlocal := hsupport _ hn
      rw [map_mul, map_mul, map_inv, (σ).finiteLocalMap_diagonal] at hlocal
      exact hγ ((isRegularAtPlace_diagonal_iff D cq w γ).mp
        ((isRegularAtPlace_conj_iff D cq w _ _).mp hlocal))
  simp only [twistedOrbitalIntegral, hz, Pi.zero_apply, integral_zero]

section GeometricSide

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace

open scoped Classical in
/-- The auxiliary support condition permits restricting the geometric sum to regular
rational representatives. -/
theorem GeometricSide.value_eq_sum_regular
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q) n)
    (w : FinitePlacesAbove K (rationalPrimePlace q))
    {μH : Measure (QuotientPoints σ)} {fInf : (σ).Points ℝ → ℂ}
    {φ : (σ).FiniteAdelicPoints → ℂ} (S : GeometricSide σ μH fInf φ)
    (hsupport : HasRegularFiniteSupportAt D q cq w φ) :
    S.value = ∑ i ∈ Finset.univ.filter (fun i => IsRegularRational D (S.rep i)),
      ((S.rationalQuotientMeasure i Set.univ).toReal : ℂ) *
        orbitalIntegral (rationalPoint σ (S.rep i)) (S.quotientMeasure i)
          (orbitTest σ fInf φ (S.rep i)) := by
  unfold value
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
  have hnonregular : ¬ IsRegularRational D (S.rep i) := fun h =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [nonregularGeometricVanishing D cq w fInf φ hsupport (S.rep i) (S.quotientMeasure i)
    hnonregular, mul_zero]

end GeometricSide

end Langlands.Shimura.KottwitzGlobal
