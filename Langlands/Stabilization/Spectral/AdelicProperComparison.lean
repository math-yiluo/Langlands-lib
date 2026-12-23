import Langlands.Stabilization.Spectral.AdelicProperLevi

/-! # Proper terms on a null test or under spectral induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global

namespace Langlands.Stabilization.Spectral

open Descent
open Local.WeightedCharacters

attribute [local instance] SphericalModel.affine SphericalModel.finiteType

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {V : Finset (FinitePlace F)}
  {W : Type} [Group W] [TopologicalSpace W] {t : Bool}

namespace AdelicProperLevi

variable (P : AdelicProperLevi.{v,w,v',w',u} D V W t)

def stablePart (A : P.twist.Stability) (l : P.Label) : P.index → ℂ :=
  P.spectrum.part (P.family.stableCoefficients A P.d) V l.val.1 l.val.2

namespace Values

variable {P} {s : P.Entry → LeviSeries F W} (C : P.Values s)

/-- The central correction for the identity Levi datum. -/
def correction (x : Extra t) (l : P.Label) : ℂ :=
  centralSum (s (.inr x)) (fun y => C.extra x y l)

/-- Lower stability and the X.4.9 inner formula at a null ambient test.
`stable` gives the stable weighted characters at that test. -/
structure Inner (A : P.twist.Stability) (stable : P.Label → LeviCharacter P.spectrum V) : Prop where
  proper : t = true
  lower : ∀ l, A.StableAt P.levels V (P.spectrum.trace (P.stablePart A l))
  subtract : ∀ x l, (C.invariant l).eval (P.stablePart A l) - C.correction x l =
    (stable l).eval (P.stablePart A l)
  vanishes : ∀ l, A.StableAt P.levels V (P.spectrum.trace (P.stablePart A l)) →
    (stable l).eval (P.stablePart A l) = 0

end Values
end AdelicProperLevi

/-- The stable expansion on triplet classes and its two spectral indexings
at one test. The ambient datum index is `J`, with global coefficient `z`. -/
structure ProperExpansion (D : AdelicTwist F G) (V : Finset (FinitePlace F))
    (W : Type) [Group W] [TopologicalSpace W] (t : Bool) {J : Type u} (z : J → ℂ) where
  M : Type
  [finite : Fintype M]
  P : M → AdelicProperLevi.{v,w,v',w',u} D V W t
  T : SpectralTriplets F W J M (fun m => (P m).Entry)
  identifies : ∀ m, (P m).Identifies (T.series m)
  weights : T.Weights z (fun m => (P m).weyl) (fun m => (P m).coefficient)
  f : T.O → ℂ
  C : ∀ m, (P m).Values (T.series m)
  expands : ∀ m a, ExpandsAtLabels (T.series m a) (T.atClass f (.inl ⟨m, a⟩)) ((C m).terms a)
  X : T.R → Type
  other : ∀ r, (T.s (.inr r)).Parameter → X r → ℂ

attribute [instance] ProperExpansion.finite

namespace ProperExpansion

variable {J : Type u} {z : J → ℂ} (E : ProperExpansion.{v,w,v',w',u} D V W t z)

/-- X.4.9 for all series, including the ones without a relevant Levi. -/
def LocalComparison : Prop :=
  E.T.Nonrelevant E.f E.X E.other ∧ ∀ m, (E.C m).Comparison

/-- Inner subtraction on a null test, at each proper Levi. -/
def Inner : Prop := t = true ∧ ∀ m, ∃ A stable, (E.C m).Inner A stable

/-- X.5.10 for the entire list of proper Levis in the full expansion. -/
def SpectralInduction : Prop := t = false ∧ ∀ m, (E.P m).SpectralInduction

/-- Proper part of the invariant expansion with its relative Weyl orders. -/
def invariant : ℂ := ∑ m, ((E.P m).weyl : ℂ)⁻¹ * ∑' l, (E.C m).ordinary l

/-- Proper part of the stable expansion for one ambient datum. -/
def endoscopic (j : J) : ℂ := E.T.proper E.f j

end ProperExpansion

/-- The proper terms cancel on a null test in X.5.8, and on every test
under spectral induction in X.5.11. -/
def AdelicProperComparisonStatement : Prop :=
  TripletDescentStatement.{0,u,u,u,u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : AdelicTwist F G} {V : Finset (FinitePlace F)}
    {W : Type} [Group W] [TopologicalSpace W] {t : Bool}
    {J : Type u} [Fintype J] {z : J → ℂ} (E : ProperExpansion.{v,w,v',w',u} D V W t z),
    E.LocalComparison → (E.Inner ∨ E.SpectralInduction) →
    (∀ m l, (E.C m).ordinary l = (E.C m).contribution l) ∧
    (∀ m, Summable (E.C m).ordinary) ∧
    E.invariant = ∑ j, z j * E.endoscopic j

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.AdelicProperComparisonStatement
