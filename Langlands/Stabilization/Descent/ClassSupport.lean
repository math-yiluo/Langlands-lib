import Langlands.Stabilization.Descent.GeometricCoefficients
import Langlands.Stabilization.Descent.HeightTransfer

/-! # Rational support of recursive geometric coefficients -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global Global.AdelicGroupPoints GroupScheme StableCorrespondence
open SupportHeight HeightTransfer GroupScheme.GaloisPointComparison

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Input

variable (A : Input F V)

abbrev G := A.X.group.G
abbrev Point := A.X.space.Point
abbrev Product := ∀ v : V, PlaceGroupPoints F A.G v

/-- Coordinates of a local point on the original group over the completed ring. -/
def coord : ∀ v : Place F, rationalPoints (atCompletion A.X.space v).group ≃*
    PlaceGroupPoints F A.G v
  | .inl w => project F A.G w.Completion
  | .inr w => project F A.G (FiniteCompletion F w)

local instance pointTopology (w : FinitePlace F) :
    TopologicalSpace (rationalPoints (atCompletion A.X.space (.inr w)).group) :=
  let B := atCompletion A.X.space (.inr w)
  letI := B.reductive.isAffineHom
  letI := isAffine_of_isAffineHom B.group.X.hom
  Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology
    (Geometric.AtPlace F (.inr w)) B.group.X

/-- The compact subgroup outside `V`, extended by the trivial subgroup on `V`. -/
def levelGroup : ∀ v, Subgroup (PlaceGroupPoints F A.G v)
  | .inl _ => ⊥
  | .inr w => if h : (Sum.inr w : Place F) ∉ V then
      (A.levels w h).val.K.map (A.coord (.inr w)).toMonoidHom else ⊥

def origin : ∀ v, PlaceGroupPoints F A.G v
  | .inl _ => 1
  | .inr w => if h : (Sum.inr w : Place F) ∉ V then
      A.coord (.inr w) (A.levels w h).val.origin else 1

def GoodLevels : Prop :=
  (∀ v, IsCompact (A.levelGroup v : Set (PlaceGroupPoints F A.G v))) ∧
    ∀ᶠ v in cofinite, A.origin v ∈ A.levelGroup v

def diagonal (a : A.Point) (v : Place F) : PlaceGroupPoints F A.G v :=
  atPlace F A.G v (rational F A.G (rationalCoeffEquiv F A.G a.val))

def realization (p : Points A.X.space V) : A.Product :=
  fun v => A.coord v (p v).val

def Projects (a : A.Point) (C : Set (Points A.X.space V)) : Prop :=
  ∃ p ∈ C, A.realization p = fun v : V => A.diagonal a v.val

def IntegralOutside (a : A.Point) : Prop :=
  ∀ v ∉ V, Meets F A.G A.X.twist v (A.levelGroup v) (A.origin v) (A.diagonal a v)

/-- Support input from the invariant distribution on individual rational classes. -/
def InvariantSupport : Prop :=
  ∀ C, A.coeff C ≠ 0 → ∃ a : A.Point, A.Projects a C.val ∧ A.IntegralOutside a

def HeightZero (a : A.Point) : Prop :=
  letI := A.X.group.reductive.isAffineHom
  letI := isAffine_of_isAffineHom A.G.X.hom
  ∀ χ : rationalCharacters A.G, characterRestrict A.X.twist.hom χ = χ →
    height F A.G χ V A.origin (A.diagonal a) = 0

end Input

/-- A rational lift into the ambient class, with local norm diagrams and a
common rational offset on the two choices of origin for each character. -/
def Term.RationalLifting {A B : Input F V} {D : A.X.Datum} (e : Term A B D) : Prop :=
  letI := A.X.group.reductive.isAffineHom
  letI := B.X.group.reductive.isAffineHom
  ∀ (O : A.Class) (P : B.Class), P ∈ endoscopicClasses e.charts O →
    ∀ δ : B.Point, B.Projects δ (members P) →
    ∃ a : A.Point, A.Projects a (members O) ∧
      ∀ χ : rationalCharacters A.G, characterRestrict A.X.twist.hom χ = χ →
      ∃ ψ : rationalCharacters B.G, characterRestrict B.X.twist.hom ψ = ψ ∧
      ∃ c : RationalGroupPoints F (Line F),
        (∀ v ∈ V, Matches F A.G B.G A.X.twist B.X.twist χ ψ c v
          (A.diagonal a v) (B.diagonal δ v)) ∧
        (∀ v ∉ V, Matches F A.G B.G A.X.twist B.X.twist χ ψ c v (A.origin v) (B.origin v))

namespace System

/-- Rational support in VI.5.3(1) given invariant support and rational lifting. -/
def ClassSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V),
    (∀ i : S.Inner, (S.input i.val).GoodLevels) →
    (∀ i : S.Inner, (S.input i.val).InvariantSupport) →
    (∀ (i : S.Inner) j, ((S.family i.val).term j).RationalLifting) →
    ∀ (i : S.Inner) (O : (S.input i.val).Class), S.SA i O ≠ 0 →
      ∃ a : (S.input i.val).Point, (S.input i.val).Projects a (members O) ∧
        (S.input i.val).HeightZero a

end System

end Langlands.Stabilization.Descent.GeometricCoefficients
