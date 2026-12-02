import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.Representation.GodementJacquet.Zeta

/-! # Zeta data of a representation of the unit group of a simple algebra

The definitions are stated for a ring `B` with a topology (and, for the zeta data, an
`F`-algebra structure and a σ-algebra); the intended case is a central simple algebra of degree
`n` over a nonarchimedean local field `F` of characteristic `0`. Let `π` be a representation of
`Bˣ`. `simpleCoefficients π` is the set of functions on `B` that vanish off
`Bˣ` and whose restriction to `Bˣ` lies in the span of the coefficients of `π`
(`biSmoothMatrixCoefficients`). `HasSimpleZetaData q absF n ψ π` records consequences of the
assertions (1), (2) and (4) of Godement–Jacquet 1972, Theorem 3.3, for `π`: for some additive
Haar measure on `B` and one nonzero rational function `γ` of `q^(-s)`, the zeta integrals
`Z(Φ, s + (n - 1)/2, f)` and `Z(Φ̂, s + (n - 1)/2, f̌)` of every Schwartz–Bruhat function `Φ`
and every `f` of `simpleCoefficients π` converge absolutely on a right half-plane, which may
depend on `Φ` and `f`, agree there with rational functions `R` and `R'` of `q^(-s)`, given
individually for each `Φ` and `f`, and `R'(q^(-(1 - s))) = γ(q^(-s)) R(q^(-s))`. Theorem 3.3
itself gives one half-plane of convergence for all `Φ` and `f` and fixed Euler factors.

`Φ̂` is computed with `n⁻¹` times the trace of left multiplication, which is the reduced trace of
Godement–Jacquet's Fourier transform (3.1) when `(n : F) ≠ 0`, for instance in characteristic
`0`. -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.HarmonicAnalysis Langlands.RankinSelberg Langlands.Automorphic.DivisionHeckeClass

section Coefficients

variable {B : Type*} [Ring B] [TopologicalSpace B] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The coefficients of the representation `π` of `Bˣ`, extended by `0` to `B`: the functions
`f : B → ℂ` that vanish at every non-unit and whose restriction to `Bˣ` lies in
`biSmoothMatrixCoefficients π`, the span of the functions `g ↦ ℓ(π(g) v)` with `v` a smooth
vector and `ℓ` a smooth linear form. -/
def simpleCoefficients (π : Representation ℂ Bˣ V) : Set (B → ℂ) :=
  {f | (fun u : Bˣ => f u) ∈ biSmoothMatrixCoefficients π ∧ ∀ x : B, ¬ IsUnit x → f x = 0}

end Coefficients

section Data

variable {F : Type*} [Field F] [TopologicalSpace F] {B : Type*} [Ring B] [Algebra F B]
  [TopologicalSpace B] [MeasurableSpace B] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Zeta data for the representation `π` of the units of an `F`-algebra `B` of degree `n`,
consequences of the assertions (1), (2) and (4) of Godement–Jacquet 1972, Theorem 3.3: there are
a nonzero rational function `γ` and an additive Haar measure `meas` on `B` such that for every
Schwartz–Bruhat function `Φ` on `B` and every `f ∈ simpleCoefficients π` there are rational
functions `R`, `R'` with

* `Z(Φ, s + (n - 1)/2, f)` absolutely convergent on a right half-plane depending on `Φ` and `f`
  and equal there to `R(q^(-s))` (`HasShiftedSimpleZetaValue`),
* `Z(Φ̂, s + (n - 1)/2, f̌)` absolutely convergent on a right half-plane depending on `Φ` and
  `f` and equal there to `R'(q^(-s))`, where `Φ̂ = simpleFourier ψ n meas Φ` and
  `f̌(x) = f(x⁻¹)` (`Ring.inverse`),
* `R'(q^(-(1 - s))) = γ(q^(-s)) R(q^(-s))` wherever the three rational functions are defined
  (`GammaFunctionalEquation q 1 0`). -/
def HasSimpleZetaData (q : ℕ) (absF : F → ℝ) (n : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (π : Representation ℂ Bˣ V) : Prop :=
  ∃ gam : RatFunc ℂ, gam ≠ 0 ∧ ∃ meas : Measure B, meas.IsAddHaarMeasure ∧
    ∀ Φ : SchwartzBruhat B, ∀ f ∈ simpleCoefficients π, ∃ R R' : RatFunc ℂ,
      HasShiftedSimpleZetaValue q absF n meas (Φ : B → ℂ) f R ∧
      HasShiftedSimpleZetaValue q absF n meas (simpleFourier ψ n meas (Φ : B → ℂ))
        (fun x => f (Ring.inverse x)) R' ∧
      GammaFunctionalEquation q 1 0 gam R R'

end Data

end Langlands.GodementJacquet.SimpleAlgebra
