import Langlands.AbelianScheme.LieFunctor
import Langlands.AlgebraicGeometry.Picard.TangentSpaceStalkDerivation
import Langlands.AlgebraicGeometry.PointTopology.RationalSchemePoints
import Langlands.GroupScheme.Rational.Characters
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

/-! # The complex exponential of an abelian scheme -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.Picard

/-- The actual test field for complex abelian schemes. -/
abbrev ComplexBase : Scheme := Spec (CommRingCat.of ℂ)

/-- The actual identity-test point group, written additively. -/
abbrev ComplexPoints (A : AbelianScheme ComplexBase) :=
  Additive (GroupScheme.rationalPoints A.toGrp)

/-- The complex point topology induced from the Library's scheme point topology. -/
@[instance_reducible]
def complexPointTopology (A : AbelianScheme ComplexBase) : TopologicalSpace (ComplexPoints A) :=
  rationalSchemeTopology ℂ A.X

/-- An algebraic homomorphism on the actual complex point groups. -/
def complexPointMap {A B : AbelianScheme ComplexBase} (f : A ⟶ B) :
    ComplexPoints A →+ ComplexPoints B :=
  (GroupScheme.rationalPoints.map (groupHom f)).toAdditive

/-- The complex linear map on the global sections of the relative Lie module. -/
abbrev complexLieFunctor : AbelianScheme ComplexBase ⥤ ModuleCat (CommRingCat.of ℂ) :=
  lieFunctor ComplexBase ⋙ _root_.AlgebraicGeometry.moduleSpecΓFunctor

/-- The algebraic tangent space at the identity of the actual abelian scheme. -/
abbrev ComplexLie (A : AbelianScheme ComplexBase) := complexLieFunctor.obj A

variable (A : AbelianScheme ComplexBase)

/-- Evaluate a local regular function at an actual point via the stalk at that
point. The zero extension lets analytic assertions refer to a total function. -/
def complexLocalValue (p : ComplexPoints A) (U : A.X.left.Opens) (a : Γ(A.X.left, U)) : ℂ := by
  classical
  exact if hp : p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U then
    pointEval A.X p.toMul (A.X.left.presheaf.germ U _ hp a)
  else 0

/-- Evaluate the algebraic tangent vector at the identity on the germ of a
local function there, using the relative cotangent definition of `Lie`. -/
def complexTangentValue (t : ComplexLie A) (U : A.X.left.Opens)
    (hu : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈ U)
    (a : Γ(A.X.left, U)) : ℂ := by
  let e : GroupScheme.rationalPoints A.toGrp := 1
  letI := stalkAlgebraOver A.X.hom (e.left (IsLocalRing.closedPoint ℂ))
  letI := (rationalStalkAugmentation A.X.hom e.left (Over.w e)).toRingHom.toAlgebra
  exact tangentSpaceAtPointDerivationEquiv A.X e t (A.X.left.presheaf.germ U _ hu a)

/-- A complex exponential based on the actual algebraic tangent space. Its
kernel is the full period lattice. The local evaluations express holomorphy
and normalize the differential at zero to the supplied Lie coordinates. -/
structure ComplexExponential where
  dimension : ℕ
  coordinates : (Fin dimension → ℂ) ≃ₗ[ℂ] ComplexLie A
  exp : (Fin dimension → ℂ) →+ ComplexPoints A
  quotient : @IsQuotientMap _ _ inferInstance (complexPointTopology A) exp
  [discrete : DiscreteTopology exp.ker.toIntSubmodule]
  [full : IsZLattice ℝ exp.ker.toIntSubmodule]
  analyticAt (x : Fin dimension → ℂ) (U : A.X.left.Opens) (a : Γ(A.X.left, U))
      (hx : (exp x).toMul.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    AnalyticAt ℂ (fun y => complexLocalValue A (exp y) U a) x
  derivative (v : Fin dimension → ℂ) (U : A.X.left.Opens) (a : Γ(A.X.left, U))
      (hu : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈ U) :
    HasDerivAt (fun z : ℂ => complexLocalValue A (exp (z • v)) U a)
      (complexTangentValue A (coordinates v) U hu a) 0

attribute [instance] ComplexExponential.discrete ComplexExponential.full

/-- A family of complex exponentials with functoriality for every actual
algebraic homomorphism over the complex field. -/
structure ComplexExponentialSystem where
  obj : ∀ A : AbelianScheme ComplexBase, ComplexExponential A
  naturality {A B : AbelianScheme ComplexBase} (f : A ⟶ B)
      (x : Fin (obj A).dimension → ℂ) :
    (obj B).exp ((obj B).coordinates.symm ((complexLieFunctor.map f).hom
      ((obj A).coordinates x))) = complexPointMap f ((obj A).exp x)

/-- The exponential description of complex abelian varieties, using the
canonical complex point topology and the algebraic Lie functor. -/
def ComplexExponentialStatement : Prop := Nonempty ComplexExponentialSystem

end Langlands.AbelianScheme
