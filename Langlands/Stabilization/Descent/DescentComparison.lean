import Langlands.Stabilization.Descent.DescentTriples
import Langlands.Stabilization.Descent.DescentFinal

/-! # Comparison at a stable parameter by MW VII.5 and VII.8 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Field Global StableParameters DescentMarking DescentRefinement DescentFinal
open Endoscopy.TwistedConjugacy Filter
open scoped Classical

universe u v w z

namespace DescentComparison

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} (L : E.Torus) (p : Pair E.C)

/-- Common coordinates for the two evaluations of the sum of VII.5.9(2).
Tests, transfer factors and the auxiliary choices can vary with the pair
and the original test. -/
structure Data where
  P : DescentPlaces F
  [act : MulDistribMulAction (absoluteGaloisGroup F) P.G]
  [finite : Fintype (P.Profile V)]
  R : Finset P.D.Y
  Y : DescentAssembly.Family.{v,w} P V R
  Z : DescentAssembly.Family.Cover.{z,v,w} Y
  coord : Z.C = E.C
  pair : HEq Z.p p
  chambers : HEq Z.chambers (E.H E.i)
  π : L.Triple p → Y.H
  rows : L.Rows p Y π
  classes : Rational Z (A := E.S.input E.i)

namespace Data

attribute [instance] act finite

variable {L p} (B : Data L p)

/-- Orbit hypotheses needed in the presence of a rational stable class. -/
def Orbits : Prop :=
  ∃ (X : Type) (_ : MulAction B.P.G X) (a : X),
    B.P.D.j.range ≤ MulAction.stabilizer B.P.G a ∧
    (B.P.D.j.range.subgroupOf (MulAction.stabilizer B.P.G a)).FiniteIndex ∧
    ∃ X₀ : Finset B.P.D.Y, ∀ y ∈ B.P.outside V, ∃ t ∈ X₀,
      ∃ g ∈ fixedGroup B.P.Γ B.P.G, y.val⁻¹ • a = g • (t.val⁻¹ • a)

/-- The rational realization, support, level comparison and centralizer
inclusions of VII.8.4 in the common coordinates. -/
def Geometry : Prop :=
  let D := E.P.data E.i
  let c := B.classes
  (p.classOf ∈ Set.range D.chi → B.Orbits ∧ B.P.Represents V B.R) ∧
  (∀ d : B.R, ∀ C, d.val ∈ c.fibre C ↔ c.label d = C) ∧
  (∀ C y t, y ∈ c.fibre C → B.P.D.doubleClass y = B.P.D.doubleClass t → t ∈ c.fibre C) ∧
  (∀ C, (c.fibre C).Nonempty ↔ D.label C = p.classOf) ∧
  (∀ C, ∀ y ∈ c.fibre C, y ∈ B.P.outside V ↔ MeetsLevels C) ∧
  (∀ C, D.label C = p.classOf → D.coeff C ≠ 0 → MeetsLevels C) ∧
  (∀ d y, y ∈ c.fibre (c.label d) ↔ (c.chart d).Conjugate y) ∧
  (∀ d, Function.Injective (c.i d) ∧ (c.i d).range =
    (c.chart d).E.j.range.comap ((c.chart d).C.i.comp
      (fixedGroup (absoluteGaloisGroup F) (c.chart d).C.Z).subtype))

/-- The comparison for individual triples, the transfer and volume inputs
on local profiles, stabilization at the identity of the simply connected
groups, the covering identity and the rational coefficient formula. -/
def Evaluations (f : (E.S.input E.i).ordinary.Q) : Prop :=
  L.Individual p B.Y B.π B.rows f ∧ (∀ h, B.P.GoodAway V (B.Y.A h)) ∧
  B.Y.Comparisons ∧ (∀ d, (B.Y.m d).τ ≠ 0) ∧
  (∀ d, ∀ᶠ W in atTop, (∀ a, B.Z.Matches W d a) ∧ B.Z.Comparison W d) ∧
  (∀ d, ∀ᶠ W in atTop, B.classes.Formula (E.P.data E.i) f W d)

end Data
end DescentComparison

/-- The proposition in VII.5.1 and the corresponding equality in VII.3.3
at one parameter, conditional on the geometric and arithmetic comparisons. -/
def DescentComparisonStatement : Prop :=
  ChamberParametersStatement → ChamberFibreStatement → DescentMarkingStatement.{0} →
  DescentRefinementStatement.{u} → DescentTriplesStatement.{u,v,w} →
  DescentRepresentativesStatement → DescentUniformStatement.{v,0,0} →
  DescentAssemblyStatement.{v,w} → DescentIdentityStatement.{z} →
  DescentEliminationStatement.{v,w,z} → DescentCoverStatement.{v,w,z} →
  DescentComponentsStatement → DescentFixedStatement → DescentConjugacyStatement →
  DescentFinalStatement.{v,w,z} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (L : E.Torus) (x : Stab E.C),
    (∀ i, ContinuousWeyl (E.P.data i).source) → E.FiniteClasses x →
    (∀ p ∈ (E.H E.i).fibre x, ∀ f : (E.S.input E.i).ordinary.Q,
      ∃ B : DescentComparison.Data.{u,v,w,z} L p, B.Geometry ∧ B.Evaluations f) →
    (∀ p ∈ (E.H E.i).fibre x, L.refined p = (E.P.data E.i).invariant x) ∧
      (E.P.data E.i).invariant x = E.P.expansion E.R E.D E.i x

end Langlands.Stabilization.Descent
