import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.RealReductive.Instances.GeneralLinear
import Langlands.Representation.RealReductive.Tempered

/-!
# Langlands parameters of Hilbert representations of `GL_n(ℝ)` and `GL_n(ℂ)`

A Hilbert representation `τ` of `GL_n(F)`, `F = ℝ` or `ℂ`, has the Langlands parameter `ds` of
the Library's archimedean correspondence for general linear groups when its smooth `K`-finite
vectors are infinitesimally equivalent to the `K`-finite functions of an irreducible
admissible `Block F n` with parameter `ds` (`IsRealHilbertParameter`,
`IsComplexHilbertParameter`). A parameter is bounded when all its exponents have real part
`0` (`IsBoundedReal`, `IsBoundedComplex`).

`TemperedGLParameterStatement` asserts that every irreducible unitary tempered Hilbert
representation of `GL_n(ℝ)` or `GL_n(ℂ)` has a bounded Langlands parameter. The module states
the proposition and proves nothing.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean MeasureTheory
open scoped Matrix.Norms.Operator

-- As in `Langlands.Archimedean.StandardModule`: the charts on units need reduction through the
-- normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

universe v

/-- `ds` is a Langlands parameter of the Hilbert representation `τ` of `GL_n(ℝ)`: the smooth
`O(n)`-finite vectors of `τ` are infinitesimally equivalent to the `O(n)`-finite functions of
an irreducible admissible block of `GL_n(ℝ)` whose Langlands parameter is `ds`. -/
def IsRealHilbertParameter {n : ℕ} (τ : HilbertRepresentation.{0, v} (GeneralLinear n ℝ))
    (ds : List RealBlock) : Prop :=
  ∃ bl : Block ℝ n, bl.IsIrreducibleAdmissible ∧
    IsInfinitesimallyEquivalent (matrixModel ℝ n) τ.action (unitaryCompact ℝ n) bl.space ∧
    IsRealLanglandsParameter bl ds

/-- `ds` is a Langlands parameter of the Hilbert representation `τ` of `GL_n(ℂ)`: the smooth
`U(n)`-finite vectors of `τ` are infinitesimally equivalent to the `U(n)`-finite functions of
an irreducible admissible block of `GL_n(ℂ)` whose Langlands parameter is `ds`. -/
def IsComplexHilbertParameter {n : ℕ} (τ : HilbertRepresentation.{0, v} (GeneralLinear n ℂ))
    (ds : List ComplexCharacterData) : Prop :=
  ∃ bl : Block ℂ n, bl.IsIrreducibleAdmissible ∧
    IsInfinitesimallyEquivalent (matrixModel ℂ n) τ.action (unitaryCompact ℂ n) bl.space ∧
    IsComplexLanglandsParameter bl ds

/-- A list of real blocks is bounded when every block has exponent of real part `0`. -/
def IsBoundedReal (ds : List RealBlock) : Prop :=
  ∀ x ∈ ds, realBlockExponent x = 0

/-- A list of characters of `ℂ^×` is bounded when every exponent has real part `0`. -/
def IsBoundedComplex (ds : List ComplexCharacterData) : Prop :=
  ∀ d ∈ ds, d.exponent.re = 0

/-- **Bounded parameters of tempered representations of `GL_n(ℝ)` and `GL_n(ℂ)`.** Every
irreducible unitary Hilbert representation `τ` of `GL_n(F)`, `F = ℝ` or `ℂ`, that is tempered
(`IsTempered`, for a Haar measure on the zero group `{g : |det g| = 1}`) has a bounded
Langlands parameter. -/
def TemperedGLParameterStatement : Prop :=
  (∀ (n : ℕ) (τ : HilbertRepresentation.{0, v} (GeneralLinear n ℝ)), τ.IsUnitary →
    τ.IsIrreducible →
    ∀ [MeasurableSpace (glReal n).zeroGroup] [BorelSpace (glReal n).zeroGroup]
      (μ : Measure (glReal n).zeroGroup), μ.IsHaarMeasure → IsTempered (glReal n) τ μ →
      ∃ ds, IsRealHilbertParameter τ ds ∧ IsBoundedReal ds) ∧
  (∀ (n : ℕ) (τ : HilbertRepresentation.{0, v} (GeneralLinear n ℂ)), τ.IsUnitary →
    τ.IsIrreducible →
    ∀ [MeasurableSpace (glComplex n).zeroGroup] [BorelSpace (glComplex n).zeroGroup]
      (μ : Measure (glComplex n).zeroGroup), μ.IsHaarMeasure → IsTempered (glComplex n) τ μ →
      ∃ ds, IsComplexHilbertParameter τ ds ∧ IsBoundedComplex ds)

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
