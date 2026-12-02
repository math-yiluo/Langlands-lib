import Langlands.Algebra.CentralSimpleReducedTrace
import Langlands.Automorphic.CuspidalWhittaker.AdelicCharacter
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.Factors.FiniteComparisonStatement
import Langlands.Global.IdeleAbsoluteValue
import Langlands.Global.RankinSelberg.SchwartzBruhat
import Langlands.GroupScheme.FiniteAlgebraUnitsSplitting
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Representation.Unitary.DiscretePart

/-! # The global Godement–Jacquet equation for a division algebra -/

noncomputable section

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct

namespace Langlands.Automorphic.DivisionZeta

open CentralSimple Global GroupScheme
open Global.RankinSelbergGlobal Global.RestrictionSplitCentre

section AdelicData

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]

/-- The actual scalar extension of the algebra to the full adele ring. -/
abbrev AdelicAlgebra := Adeles F ⊗[F] A

variable [FiniteDimensional F A]

local notation "B" => AdelicAlgebra F A
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "d" => Module.finrank F A

/-- Coordinates in the scalar extension of `Module.finBasis F A`, written as one row. -/
def rowCoordinates : B ≃ RowVector F d :=
  ((Module.finBasis F A).baseChange (Adeles F)).equivFun.toEquiv.trans
    { toFun := fun x => Matrix.of fun _ => x
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => Matrix.ext fun i j =>
        congrArg (fun k : Fin 1 => x k j) (Subsingleton.elim 0 i) }

/-- The product adelic topology in a scalar basis of the algebra. -/
abbrev algebraTopology : TopologicalSpace B :=
  TopologicalSpace.induced (rowCoordinates F A) inferInstance

/-- The Borel sigma algebra of the adelic algebra. -/
abbrev algebraBorel : MeasurableSpace B :=
  @borel B (algebraTopology F A)

attribute [local instance] algebraBorel

/-- The additive measure on the adelic algebra for which the rational lattice has
covolume one, transported from the covolume-one measure on adelic rows. -/
def additiveMeasure : Measure B :=
  letI : MeasurableSpace (RowVector F d) := borel _
  Measure.map (rowCoordinates F A).symm (rectangleMeasure F 1 d)

/-- The adelic Schwartz–Bruhat space in scalar coordinates, with Schwartz archimedean
part and locally constant compactly supported finite part. -/
def IsSchwartzBruhat (Φ : B → ℂ) : Prop :=
  (fun x => Φ ((rowCoordinates F A).symm x)) ∈ schwartzBruhat F d

/-- The adelic point of the unit group scheme as a unit of the adelic algebra. -/
def adelicUnitEquiv : AdelicGroupPoints F G ≃* Bˣ :=
  FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F (Adeles F))

/-- The canonical right regular matrix coefficient associated to two quotient `L²` vectors. -/
def coefficient (hG : IsConnectedReductive G)
    (u v : Lp ℂ 2 (canonicalMeasure F G)) (g : AdelicGroupPoints F G) : ℂ :=
  inner ℂ v (canonicalL2RightAction F G centralSplitTorusCharacter hG g u)

variable [Algebra.IsCentral F A] [IsSimpleRing A]

/-- The reduced trace extended linearly from `F` to the full adeles. -/
def adelicReducedTrace : B →ₗ[Adeles F] Adeles F :=
  (TensorProduct.AlgebraTensorModule.rid F (Adeles F) (Adeles F)).toLinearMap ∘ₗ
    (reducedTraceLinear F A).baseChange (Adeles F)

/-- The Fourier transform for the pairing `(y, x) ↦ ψ(Trd(y * x))`, the standard
adelic character `ψ` and the covolume-one additive measure. -/
def fourier (Φ : B → ℂ) (y : B) : ℂ :=
  ∫ x, Φ x * (CuspidalWhittaker.adelicCharacter F (adelicReducedTrace F A (y * x)) : ℂ)
    ∂additiveMeasure F A

/-- The normalized idelic absolute value of the reduced norm of an adelic group point. -/
def reducedNormAbs (g : AdelicGroupPoints F G) : ℝ :=
  ((IdeleAbsoluteValue.full F
    (reducedNormUnits F A (Adeles F) (adelicUnitEquiv F A g)) : ℝ≥0) : ℝ)

/-- The integrand of `Z(Φ, s, f)` for the unshifted exponent on the unit group. -/
def zetaIntegrand (Φ : B → ℂ) (f : AdelicGroupPoints F G → ℂ) (s : ℂ)
    (g : AdelicGroupPoints F G) : ℂ :=
  Φ (adelicUnitEquiv F A g : B) * f g * (reducedNormAbs F A g : ℂ) ^ s

/-- The global zeta integral with the Library's multiplicative Haar measure. -/
def zetaIntegral (Φ : B → ℂ) (f : AdelicGroupPoints F G → ℂ) (s : ℂ) : ℂ :=
  ∫ g, zetaIntegrand F A Φ f s g ∂Measure.haar

/-- Absolute convergence on `Re(s) > n` and agreement there with a meromorphic continuation
on `ℂ`, holomorphic on the right half-plane. -/
def IsZetaContinuation (Φ : B → ℂ) (f : AdelicGroupPoints F G → ℂ) (Z : ℂ → ℂ) : Prop :=
  Meromorphic Z ∧ AnalyticOnNhd ℂ Z {s : ℂ | (reducedDegree F A : ℝ) < s.re} ∧
    ∀ s : ℂ, (reducedDegree F A : ℝ) < s.re →
      Integrable (zetaIntegrand F A Φ f s) Measure.haar ∧ Z s = zetaIntegral F A Φ f s

end AdelicData

private theorem divisionIsSimple {A : Type} [Ring A] [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) : IsSimpleRing A :=
  letI : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun a =>
    (Classical.em (a = 0)).elim Or.inr fun ha => Or.inl (hdiv a ha)
  DivisionRing.isSimpleRing A

set_option maxHeartbeats 1200000 in
/-- Godement–Jacquet, Theorem 13.8, and the division-algebra Poisson argument for the
one-dimensional summands. For each coefficient `f` of an irreducible summand of `L²([G])`
and adelic Schwartz–Bruhat function `Φ`, both zeta integrals have meromorphic continuations
from `Re(s) > n` and satisfy `Z(Φ, s, f) = Z(Φ̂, n - s, f̌)`, where `f̌(g) = f(g⁻¹)`.
The equality is of punctured germs at every point. -/
def DivisionGlobalZetaFunctionalEquationStatement : Prop :=
  ∀ (F A : Type) [Field F] [NumberField F] [Ring A] [Nontrivial A] [Algebra F A]
    [FiniteDimensional F A] [Algebra.IsCentral F A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a),
    letI : IsSimpleRing A := divisionIsSimple hdiv
    let G := FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
    let hG := FiniteAlgebraUnits.isConnectedReductive F A (Module.finBasis F A)
    let π := canonicalL2RightAction F G centralSplitTorusCharacter hG
    ∀ T : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)),
      Langlands.Analysis.IsIrreducibleSubrepresentation π T →
      ∀ (u v : T) (Φ : AdelicAlgebra F A → ℂ), IsSchwartzBruhat F A Φ →
        let f := coefficient F A hG u v
        ∃ Z Zdual : ℂ → ℂ,
          IsZetaContinuation F A Φ f Z ∧
          IsZetaContinuation F A (fourier F A Φ) (fun g => f g⁻¹) Zdual ∧
          FunctionalEquationComparison.MeromorphicEq Z
            (fun s => Zdual ((reducedDegree F A : ℂ) - s))

end Langlands.Automorphic.DivisionZeta
