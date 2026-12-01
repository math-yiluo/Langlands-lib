import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.Representation.GodementJacquet.Zeta
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible

/-! # Gamma factors of the irreducible admissible representations of a non-split simple algebra

Let `F` be a finite extension of `ℚ_p`, given with a local-field topology (`PadicField` with
`PadicField.TopologicalData`), and let `B` be a central simple `F`-algebra of dimension `n²`,
with its module topology over `F`, which is not isomorphic to the matrix algebra `M_n(F)`. By
Wedderburn's theorem `B ≅ M_m(D)` with `D` a central division algebra over `F` of degree `d ≥ 2`
and `n = m d`. The proposition `NonsplitSimpleAlgebraGammaExistsStatement` asserts that every
irreducible admissible representation `π` of `Bˣ` has, for every nontrivial unitary additive
character `ψ` of `F`, a nonzero rational function `gam` of `q^(-s)` which is a Godement–Jacquet
gamma factor (`IsSimpleGammaFactor`) for the coefficients of `π`, extended by `0` to `B`, and
for some additive Haar measure on `B`.

The proposition is the case of non-split `B` of the gamma-factor existence that follows from
Godement–Jacquet 1972, Theorem 3.3 (printed pp. 30–31), for local fields of characteristic `0`.
It has the hypotheses and the conclusion of `SimpleAlgebraGammaExistsStatement` (module
`Langlands.Automorphic.SimpleAlgebraGammaExistsStatement`) together with the hypothesis that
there is no `F`-algebra isomorphism `B ≃ₐ[F] M_n(F)`. The module states the proposition and
contains no proof. -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.HarmonicAnalysis Langlands.GodementJacquet

/-- **Gamma factors of a non-split central simple algebra over a `p`-adic field**
(Godement–Jacquet 1972, Theorem 3.3, for `M_m(D)` with `D` a central division algebra of degree
`d ≥ 2`). Let `F` be a finite extension of `ℚ_p` with a local-field topology `TF`, residue
cardinality `q` and normalized absolute value `|·|`, let `B` be a central simple `F`-algebra of
dimension `n²` with its module topology over `F` and its Borel σ-algebra, such that there is no
`F`-algebra isomorphism from `B` to the algebra of `n × n` matrices over `F`, and let `ψ` be a
nontrivial unitary additive character of `F`. Let `π` be an irreducible admissible
representation of `Bˣ`. Then there are a nonzero rational function `gam` of `q^(-s)` and an
additive Haar measure on `B` for which `gam` is a gamma factor (`IsSimpleGammaFactor`) for the
set of functions on `B` that vanish off `Bˣ` and whose restriction to `Bˣ` lies in the span of
the coefficients of `π` (`biSmoothMatrixCoefficients`). -/
def NonsplitSimpleAlgebraGammaExistsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (TF : F.TopologicalData),
    letI : TopologicalSpace F.Carrier := TF.topology
    ∀ (n : ℕ) (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B],
      Algebra.IsCentral F.Carrier B → IsSimpleRing B → Module.finrank F.Carrier B = n ^ 2 →
      IsEmpty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier) →
      letI : TopologicalSpace B := moduleTopology F.Carrier B
      letI : MeasurableSpace B := borel B
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V),
        Langlands.IsAdmissible π → π.IsIrreducible →
        ∃ gam : RatFunc ℂ, gam ≠ 0 ∧ ∃ meas : Measure B, meas.IsAddHaarMeasure ∧
          IsSimpleGammaFactor TF.residueCardinality TF.normalizedAbs n ψ meas
            {f : B → ℂ | (fun u : Bˣ => f u) ∈ biSmoothMatrixCoefficients π ∧
              ∀ x : B, ¬ IsUnit x → f x = 0} gam

end Langlands.Automorphic.DivisionHeckeClass
