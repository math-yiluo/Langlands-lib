import Langlands.Stabilization.Spectral.AdelicUnitSum
import Langlands.Stabilization.Spectral.ProperRemainder
import Langlands.Stabilization.Spectral.FixedRadius

/-! # The normalized discrete operators underlying the spectral labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}

/-- Use the rational origin of the chart itself for the twisted action.
The proper regular classes carry the standard operators of X.5.1. -/
structure AdelicDiscreteModel (D : AdelicTwist F G) where
  induction : InductionData F G
  dimension : induction.d = D.dim
  A : Type
  [norm : NormedAddCommGroup A]
  [inner : InnerProductSpace ℝ A]
  [finite : FiniteDimensional ℝ A]
  [meas : MeasurableSpace A]
  [borel : BorelSpace A]
  B : Datum induction.hG A
  origin : B.a = 1
  theta : ∀ x, B.θ x = AdelicGroupAutomorphism.adelicAut F D.theta x
  omega : B.ω = D.omega
  κ : Type
  family : ProperFamily induction B κ
  inputs : ProperInputs.{0}
  [levis : Fintype κ]
  [classes : ∀ l, Fintype (RegularClass (family.levi l))]

namespace AdelicDiscreteModel

attribute [instance] norm inner finite meas borel levis classes

variable (M : AdelicDiscreteModel D) (K : AdelicLevels F G) (V : Finset (FinitePlace F))
  (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V)
  (f : D.Test)

private def changeDimension {m n : ℕ} {s : SmoothOfRelativeDimension m G.X.hom}
    {t : SmoothOfRelativeDimension n G.X.hom} (e : m = n) (j : Label F G s) : Label F G t := by
  subst n
  exact j

/-- Extend the spherical values by zero off the away subgroup. -/
def label : Label F G M.induction.hsmooth :=
  changeDimension M.dimension.symm (heckeLabel D.smooth V (K.away V) (ν, c))

omit [IsAffineHom G.X.hom] in
private theorem integrable : Integrable f.val (Measure.haar : Measure (AdelicGroupPoints F G)) :=
  f.property.1.1.1.integrable_of_hasCompactSupport f.property.1.2.1

/-- Weighted trace of the selected normalized operators at frequency `p`. -/
def value (p : M.A) : ℂ :=
  let j := M.label K V ν c
  let P := M.family.terms M.inputs j K.L V
  Operators.trace j K.L V M.B P (piDisc j K.L V M.B P (integrable f) p)

/-- The height coefficient, with the external Fourier phase of X.5.1. -/
def atHeight (X : M.A) : ℂ :=
  let j := M.label K V ν c
  coefficient j K.L V M.B (M.family.terms M.inputs j K.L V) (integrable f) X

/-- Spectral condition on a test obtained by spreading the central average
of `f` with a height profile whose value at the origin is one. -/
def IsLift (g : D.Test) : Prop :=
  ∃ φ : M.A → ℂ, Integrable φ ∧ (∫ p, φ p) = 1 ∧
    ∀ ν c p, M.value K V ν c g p = φ p * M.value K V ν c f 0

/-- The input identifying the unshifted virtual representation on each
label with the semi-finite expansion on the common irreducible spectrum. -/
def Realizes (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D) (d : I → ℂ) : Prop :=
  S.IsSemiFinite N d ∧ ∀ V, ram ⊆ V → ∀ ν c (f : D.Test),
    let j := M.label K V ν c
    let P := M.family.terms M.inputs j K.L V
    Operators.Traceable j K.L V M.B P (piDisc j K.L V M.B P (integrable f) 0) ∧
      S.trace (S.part d V ν c) f = M.value K V ν c f 0

end AdelicDiscreteModel
end Langlands.Stabilization.Spectral
