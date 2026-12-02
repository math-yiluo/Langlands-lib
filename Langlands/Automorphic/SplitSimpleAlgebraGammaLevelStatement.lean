import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.Representation.GodementJacquet.Zeta
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible

/-! # Conductor bounds and fixed vectors from the gamma factor of one coefficient

Let `F` be a finite extension of `ℚ_p`, given with a local-field topology (`PadicField` with
`PadicField.TopologicalData`), let `B` be a central simple `F`-algebra of dimension `n²` that is
isomorphic to the matrix algebra `M_n(F)`, with its module topology over `F`, and let `ψ` be a
nontrivial unitary additive character of `F`. The proposition
`SplitSimpleAlgebraGammaLevelStatement` concerns the data of an irreducible admissible
representation `π` of `Bˣ ≅ GL_n(F)`, a nonzero function `f` on `B` that vanishes off `Bˣ` and
restricts on `Bˣ` to an element of the span of the coefficients of `π`, an additive Haar measure
on `B`, and a nonzero rational function `gam` of `q^(-s)` that is a Godement–Jacquet gamma
factor (`IsSimpleGammaFactor`) for the single function `f`. It asserts that the orders
`orderAtZero gam` at `q^(-s) = 0` are bounded below, and that for every integer `N` there is one
open subgroup `U` of `Bˣ` such that `π` has a nonzero `U`-fixed vector whenever such data has
`orderAtZero gam ≤ N`.

For the Godement–Jacquet factor `γ(s, π, ψ) = ε(s, π, ψ) L(1 - s, π̃) / L(s, π)` the order at
`q^(-s) = 0` is `a(π) + n ord(b) + d(π̃)`, with `ψ(x) = ψ⁰(b x)` for a character `ψ⁰` of
conductor `𝒪_F`, `a(π)` the conductor exponent and `d(π̃) ≥ 0` the degree of `L(s, π̃)⁻¹`
(Deligne–Kazhdan–Vignéras 1984, B.1.e). The newform theorem of
Jacquet–Piatetski-Shapiro–Shalika (1981, §5.1) gives a nonnegative conductor and a fixed vector
at the conductor level for the supercuspidal blocks. Godement–Jacquet multiplicativity and
Casselman’s fixed-vector lifting give the principal congruence bound for a general irreducible
admissible representation. -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.HarmonicAnalysis Langlands.GodementJacquet

/-- **Conductor bounds and fixed vectors for `GL_n(F)`** (after Deligne–Kazhdan–Vignéras 1984,
B.1.d–e, Jacquet–Piatetski-Shapiro–Shalika 1981, §5.1, and Godement–Jacquet 1972, Theorem 3.3).
Let `F` be a finite extension of `ℚ_p` with a local-field topology `TF`, residue cardinality `q`
and normalized absolute value `|·|`, let `B` be a central simple `F`-algebra of dimension `n²`
with its module topology over `F` and its Borel σ-algebra, such that there is an `F`-algebra
isomorphism from `B` to the algebra of `n × n` matrices over `F`, and let `ψ` be a nontrivial
unitary additive character of `F`. Consider the data of an irreducible admissible
representation `π` of `Bˣ`, a nonzero function `f` on `B` that vanishes off `Bˣ` and whose
restriction to `Bˣ` lies in the span of the coefficients of `π` (`biSmoothMatrixCoefficients`),
an additive Haar measure on `B` and a nonzero rational function `gam` that is a gamma factor
(`IsSimpleGammaFactor`) for the set `{f}`. The proposition asserts two bounds.

* there is an integer `c` with `c ≤ orderAtZero gam` for all such data;
* for every integer `N` there is an open subgroup `U` of `Bˣ` such that `π` has a nonzero vector
  fixed by `U` for all such data with `orderAtZero gam ≤ N`. -/
def SplitSimpleAlgebraGammaLevelStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (TF : F.TopologicalData),
    letI : TopologicalSpace F.Carrier := TF.topology
    ∀ (n : ℕ) (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B],
      Algebra.IsCentral F.Carrier B → IsSimpleRing B → Module.finrank F.Carrier B = n ^ 2 →
      Nonempty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier) →
      letI : TopologicalSpace B := moduleTopology F.Carrier B
      letI : MeasurableSpace B := borel B
      ∀ ψ : UnitaryAdditiveCharacter F.Carrier,
        (∃ c : ℤ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V),
          Langlands.IsAdmissible π → π.IsIrreducible →
          ∀ f : B → ℂ, (fun u : Bˣ => f u) ∈ biSmoothMatrixCoefficients π →
            (∀ x : B, ¬ IsUnit x → f x = 0) → f ≠ 0 →
          ∀ (meas : Measure B) (gam : RatFunc ℂ), meas.IsAddHaarMeasure → gam ≠ 0 →
            IsSimpleGammaFactor TF.residueCardinality TF.normalizedAbs n ψ meas {f} gam →
            c ≤ orderAtZero gam) ∧
        ∀ N : ℤ, ∃ U : Subgroup Bˣ, IsOpen (U : Set Bˣ) ∧
          ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V),
          Langlands.IsAdmissible π → π.IsIrreducible →
          ∀ f : B → ℂ, (fun u : Bˣ => f u) ∈ biSmoothMatrixCoefficients π →
            (∀ x : B, ¬ IsUnit x → f x = 0) → f ≠ 0 →
          ∀ (meas : Measure B) (gam : RatFunc ℂ), meas.IsAddHaarMeasure → gam ≠ 0 →
            IsSimpleGammaFactor TF.residueCardinality TF.normalizedAbs n ψ meas {f} gam →
            orderAtZero gam ≤ N → ∃ v : V, v ≠ 0 ∧ ∀ u ∈ U, π u v = v

end Langlands.Automorphic.DivisionHeckeClass
