import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement
import Langlands.Representation.RankinSelberg.GammaFactor
import Langlands.HarmonicAnalysis.Basic
import Langlands.Global.CompletionPadic
import Langlands.LocalField.Normalization.Definitions
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.MeasureTheory.Group.Measure

/-! # Local Godement–Jacquet gamma factors of the irreducible summands of `L²([G'])`

Let `F` be a nonarchimedean local field with normalized absolute value `|·|` and residue
cardinality `q`, and let `B` be a central simple `F`-algebra of degree `n`, with additive Haar
measure `dx` and reduced norm `ν`, so that `|N_{B/F}(x)| = |ν(x)|ⁿ` is the module of
`x ↦ a x`. Godement–Jacquet (1972, §3, printed pp. 29–31) attach to a Schwartz–Bruhat function
`Φ` on `B` and a coefficient `f` of an admissible representation of `Bˣ` the zeta integral
`Z(Φ, s, f) = ∫_{Bˣ} Φ(x) f(x) |ν(x)|^s d^×x`. With `d^×x = dx / |ν(x)|ⁿ` this is
`∫_B Φ(x) f(x) |ν(x)|^(s - n) dx` (`simpleZetaIntegral`). For a nontrivial additive character `ψ`
of `F` the Fourier transform is `Φ̂(y) = ∫_B Φ(x) ψ(τ(y x)) dx` with the reduced trace `τ`
(`simpleFourier`), and the contragredient coefficient is `f̌(x) = f(x⁻¹)`. The module computes
`τ` as `Tr_{B/F} / n` (`reducedTraceOf`), the trace of left multiplication divided by `n`. This
is the reduced trace when `(n : F) ≠ 0`, in particular in characteristic `0`; when the
characteristic of `F` divides `n` it is identically `0` (division by `0` is `0` in Lean), for
example on `M₂(F₂((t)))`. The completions `E_w` of a number field used below have
characteristic `0`. Write `B = M_m(D)` with `D` a central division algebra of degree `d` over `F`,
so `n = m d`. Theorem 3.3 of Godement–Jacquet gives, for the self-dual Haar measure, the
functional equation `Z(Φ̂, 1 - s + (n - 1)/2, f̌) = γ(s) · Z(Φ, s + (n - 1)/2, f)` with
`γ(s) = (-1)^(m (d - 1)) ε(s, π, ψ) L(1 - s, π̌) / L(s, π)`, a rational function of `q^(-s)`.
The sign is printed in Theorem 3.3 (4) (printed p. 31).

`IsSimpleGammaFactor` says that a rational function `γ` satisfies this functional equation for
every Schwartz–Bruhat `Φ` and every function `f` of a given set, whenever both zeta integrals
converge on a right half-plane and have rational continuations in `q^(-s)`. The relation is
`Langlands.RankinSelberg.GammaFunctionalEquation q 1 0`. `orderAtZero γ` is the order of `γ` at
`q^(-s) = 0`.

For a number field `E`, a central simple `E`-algebra `A` with unit group scheme `G'`, and a finite
place `w`, the algebra `B = E_w ⊗[E] A` carries its module topology over `E_w`.
`memberCoefficients hG' w T` is the set of functions `x ↦ ⟪y, R'(x) z⟫` on the units of `B`
(extended by `0`), matrix coefficients of the right action `R'` of `G'(E_w)` on all of
`L²([G'])`, formed from vectors `y`, `z` of a submodule `T` of `L²([G'])` fixed by an open
subgroup of `G'(E_w)`. No invariance of `T` is assumed. When `T` is closed and invariant under
`G'(E_w)`, for instance an irreducible closed invariant subspace, these are coefficients of the
representation of `G'(E_w)` on `T`.
`IsMemberGammaFactor hG' w ψ n T gam` says that for some additive Haar measure on `B`, `gam`
satisfies the functional equation for these coefficients, with the normalized absolute value
and residue cardinality of `E_w`. For an irreducible summand `T ≅ ⊗'_v T_v`, these coefficients
and the coefficients of `T_w` have the same linear span, and the zeta integrals are linear in the
coefficient, so the functional equation for one set is the functional equation for the other.
A nonzero `gam` is then the multiplier
`(-1)^(m (d - 1)) ε(s, T_w, ψ) L(1 - s, T̃_w) / L(s, T_w)` of Godement–Jacquet for the self-dual
measure, times the positive constant `c` when the Haar measure is `c` times the self-dual one.
The module defines these objects and proves nothing about them. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.RankinSelberg

section SimpleAlgebra

variable {F : Type*} [Field F] {B : Type*} [Ring B] [Algebra F B]

/-- The power `|ν(x)|^s` of the absolute value of the reduced norm of `x` in an `F`-algebra of
degree `n`, computed as `|N_{B/F}(x)|^(s / n)` from the norm `N_{B/F}(x)`, the determinant of
left multiplication `y ↦ x y` over `F`, since `N_{B/F} = νⁿ` for a central simple algebra of
degree `n`. Here `absF` is the absolute value of `F`. -/
def reducedNormPower (absF : F → ℝ) (n : ℕ) (x : B) (s : ℂ) : ℂ :=
  ((absF (LinearMap.det (LinearMap.mulLeft F x)) : ℝ) : ℂ) ^ (s / n)

/-- The trace `Tr_{B/F}(x)` of left multiplication `y ↦ x y` over `F`, divided by `n`. For a
central simple algebra of degree `n` with `(n : F) ≠ 0`, for instance over a field of
characteristic `0`, this is the reduced trace `τ(x)`, since `Tr_{B/F} = n τ`. When the
characteristic of `F` divides `n`, `(n : F)⁻¹ = 0` and the function is identically `0`. -/
def reducedTraceOf (n : ℕ) (x : B) : F :=
  (n : F)⁻¹ * LinearMap.trace F B (LinearMap.mulLeft F x)

/-- The integrand `Φ(x) f(x) |ν(x)|^(s - n)` of the Godement–Jacquet zeta integral
`Z(Φ, s, f)` with respect to an additive Haar measure `dx` on `B`: the multiplicative measure is
`d^×x = dx / |ν(x)|ⁿ`. -/
def simpleZetaIntegrand (absF : F → ℝ) (n : ℕ) (Φ f : B → ℂ) (s : ℂ) (x : B) : ℂ :=
  Φ x * f x * reducedNormPower absF n x (s - n)

variable [MeasurableSpace B]

/-- The Godement–Jacquet zeta integral `Z(Φ, s, f) = ∫ Φ(x) f(x) |ν(x)|^s d^×x`, written over
the measure `meas` on `B` as `∫ Φ(x) f(x) |ν(x)|^(s - n) d meas(x)`. This is the Bochner
integral, which is `0` when the integrand is not integrable; convergence is stated separately. -/
def simpleZetaIntegral (absF : F → ℝ) (n : ℕ) (meas : Measure B) (Φ f : B → ℂ) (s : ℂ) : ℂ :=
  ∫ x, simpleZetaIntegrand absF n Φ f s x ∂meas

/-- The Godement–Jacquet shift `(n - 1) / 2` for an algebra of degree `n`. -/
def simpleZetaShift (n : ℕ) : ℂ :=
  ((n : ℂ) - 1) / 2

/-- The shifted zeta integral `s ↦ Z(Φ, s + (n - 1)/2, f)` converges absolutely on a right
half-plane and agrees there with the rational function `R` of `q^(-s)`
(`Langlands.RankinSelberg.HasRationalContinuation`). -/
def HasShiftedSimpleZetaValue (q : ℕ) (absF : F → ℝ) (n : ℕ) (meas : Measure B) (Φ f : B → ℂ)
    (R : RatFunc ℂ) : Prop :=
  (∃ a : ℝ, ∀ s : ℂ, a < s.re →
    Integrable (simpleZetaIntegrand absF n Φ f (s + simpleZetaShift n)) meas) ∧
  HasRationalContinuation q (fun s => simpleZetaIntegral absF n meas Φ f (s + simpleZetaShift n)) R

variable [TopologicalSpace F]

/-- The Fourier transform `Φ̂(y) = ∫ Φ(x) ψ(τ(y x)) d meas(x)` for the additive character `ψ`
of `F`, with `τ = reducedTraceOf n`. For a central simple algebra of degree `n` with
`(n : F) ≠ 0`, `τ` is the reduced trace and this is the transform (3.1) of Godement–Jacquet for
the measure `meas`. When the characteristic of `F` divides `n`, `τ = 0` and this is not the
transform (3.1). -/
def simpleFourier (ψ : UnitaryAdditiveCharacter F) (n : ℕ) (meas : Measure B) (Φ : B → ℂ)
    (y : B) : ℂ :=
  ∫ x, Φ x * ψ.complex (reducedTraceOf n (y * x)) ∂meas

variable [TopologicalSpace B]

/-- The rational function `γ` of `q^(-s)` is a gamma factor for the set `C` of functions on `B`:
for every Schwartz–Bruhat function `Φ` on `B` and every `f ∈ C`, whenever `R` and `R'` are the
rational continuations of the convergent integrals `Z(Φ, s + (n - 1)/2, f)` and
`Z(Φ̂, s + (n - 1)/2, f̌)`, with `f̌(x) = f(x⁻¹)` (`Ring.inverse`), then
`R'(q^(-(1 - s))) = γ(q^(-s)) R(q^(-s))` wherever the three rational functions are defined
(`Langlands.RankinSelberg.GammaFunctionalEquation q 1 0`). -/
def IsSimpleGammaFactor (q : ℕ) (absF : F → ℝ) (n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (meas : Measure B) (C : Set (B → ℂ)) (gam : RatFunc ℂ) : Prop :=
  ∀ Φ : SchwartzBruhat B, ∀ f ∈ C, ∀ R R' : RatFunc ℂ,
    HasShiftedSimpleZetaValue q absF n meas (Φ : B → ℂ) f R →
    HasShiftedSimpleZetaValue q absF n meas (simpleFourier ψ n meas (Φ : B → ℂ))
      (fun x => f (Ring.inverse x)) R' →
    GammaFunctionalEquation q 1 0 gam R R'

end SimpleAlgebra

/-- The order at `X = 0` of a rational function `R` of `X`: the trailing degree of its numerator
minus that of its denominator. A nonzero `R` is `X ^ orderAtZero R` times a rational function
that is defined and nonzero at `0`. -/
def orderAtZero (R : RatFunc ℂ) : ℤ :=
  (R.num.natTrailingDegree : ℤ) - (R.denom.natTrailingDegree : ℤ)

section Member

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A]

/-- The chart `G'(E_w) ≃ (E_w ⊗[E] A)ˣ` at a finite place `w`: a point of the unit group scheme
over `E_w` is a unit of `E_w ⊗[E] A` (`FiniteAlgebraUnits.affinePointsEquiv`). -/
def placeUnitChart (w : Langlands.Global.FinitePlace E) :
    PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr w) ≃*
      (FiniteCompletion E w ⊗[E] A)ˣ :=
  FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis E A) (placeCompletion E (.inr w))

variable (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))

/-- The vector `x` of `L²([G'])` is smooth at the finite place `w`: it is fixed by the right
translations by the points of an open subgroup of `G'(E_w)`. -/
def IsPlaceSmooth (w : Langlands.Global.FinitePlace E)
    (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))) : Prop :=
  ∃ K : Subgroup (PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
      (.inr w)),
    IsOpen (K : Set (PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
      (.inr w))) ∧
    ∀ b ∈ K,
      RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
        (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
          (.inr w) b) x = x

/-- The coefficient `x ↦ ⟪y, R'(x) z⟫` of `L²([G'])` at the finite place `w`, as a function on
`E_w ⊗[E] A`: at a unit `x` it is the inner product of `y` with the right translate of `z` by the
point of `G'(E_w)` with unit `x` (`placeUnitChart`), included in `G'(𝔸_E)` at `w`; at a non-unit
it is `0`. -/
def placeCoefficient (w : Langlands.Global.FinitePlace E)
    (y z : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))
    (x : FiniteCompletion E w ⊗[E] A) : ℂ := by
  classical
  exact if h : IsUnit x then
    inner ℂ y (RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
      (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        (.inr w) ((placeUnitChart w).symm h.unit)) z)
  else 0

/-- The coefficients at the finite place `w` of the submodule `T` of `L²([G'])`: the functions
`placeCoefficient hG' w y z`, formed with the right action on all of `L²([G'])`, for vectors
`y`, `z ∈ T` that are smooth at `w`. `T` need not be invariant. -/
def memberCoefficients (w : Langlands.Global.FinitePlace E)
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))) :
    Set (FiniteCompletion E w ⊗[E] A → ℂ) :=
  {f | ∃ y ∈ T, ∃ z ∈ T, IsPlaceSmooth hG' w y ∧ IsPlaceSmooth hG' w z ∧
    f = placeCoefficient hG' w y z}

/-- The rational function `γ` of `q_w^(-s)` is a local Godement–Jacquet gamma factor at the finite
place `w` of the subspace `T` of `L²([G'])`, for the additive character `ψ` of `E_w` and
the degree `n` of `A`: for some additive Haar measure on `E_w ⊗[E] A`, with its module topology
over `E_w` and its Borel σ-algebra, `γ` is a gamma factor (`IsSimpleGammaFactor`) for the
coefficients of `T` at `w`, with the residue cardinality `q_w` and the normalized absolute value
of `E_w` (`CompletionPadic.topologicalData w`). -/
def IsMemberGammaFactor (w : Langlands.Global.FinitePlace E)
    (ψ : UnitaryAdditiveCharacter (FiniteCompletion E w)) (n : ℕ)
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    (gam : RatFunc ℂ) : Prop :=
  letI : TopologicalSpace (FiniteCompletion E w ⊗[E] A) :=
    moduleTopology (FiniteCompletion E w) (FiniteCompletion E w ⊗[E] A)
  letI : MeasurableSpace (FiniteCompletion E w ⊗[E] A) := borel _
  ∃ meas : Measure (FiniteCompletion E w ⊗[E] A), meas.IsAddHaarMeasure ∧
    IsSimpleGammaFactor (CompletionPadic.topologicalData w).residueCardinality
      (CompletionPadic.topologicalData w).normalizedAbs n ψ meas (memberCoefficients hG' w T) gam

end Member

end Langlands.Automorphic.DivisionHeckeClass
