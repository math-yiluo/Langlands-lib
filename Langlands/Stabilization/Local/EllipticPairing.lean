import Langlands.Stabilization.Local.GeometricIndices
import Langlands.Stabilization.Local.PadicKey
import Langlands.Stabilization.Local.TwistedExceptional
import Langlands.Endoscopy.SimultaneousTransfer.RationalNormalizer

/-! # The two elliptic pairings in the exceptional reduction, MW X.3.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3500
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Topology ComplexConjugate

namespace Langlands.Stabilization.Local.EllipticPairing

open GroupScheme Endoscopy.SimultaneousTransfer Weighted GeometricIndices
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F} (t : LocalTriplet G)

/-- Representatives for elliptic classes within the ambient regular locus.
`measure` is in the convention of p. 1166, with the elliptic density included. -/
structure Piece where
  M : SourceSpace F
  L : SourceLevi G M
  C : ComparisonInputs t L
  [weyl : Finite L.Weyl]
  A : TwistedSplitComponent M.α
  [aff : IsAffineHom A.A.toGrp.X.hom]
  E : Set L.L.regular
  model : ∀ a : ↥E, RegularModel M.α a.val.val.val
  elliptic : ∀ a : ↥E, EllipticMeasure A a.val.val (model a)
  measure : Measure ↥E

attribute [instance] Piece.weyl Piece.aff

variable {t}

namespace Piece
variable (P : Piece t)

def constant (laws : DescentLaws.{0}) (f : G.tests.Q) (a : ↥P.E) : ℂ :=
  P.M.tests.eval a.val.val (P.L.constant laws f)

def diff (f : G.tests.Q) (a : ↥P.E) : ℂ :=
  P.C.invariant.integral (P.M.tests.eval a.val.val) f -
    P.C.E.integral P.C.stable (P.M.tests.eval a.val.val) f

def above (Q : Piece t) : Prop :=
  ∃ x : rationalPoints G.G, ∀ y, ∃ z,
    (rationalTwist G.α).conj x (Q.L.L.chart.j y) = P.L.L.chart.j z

def weight (A : TwistedSplitComponent G.α) [IsAffineHom A.A.toGrp.X.hom] : ℂ :=
  (-1 : ℂ) ^ (Lie.dimension P.A.A.toGrp - Lie.dimension A.A.toGrp) *
    (Nat.card P.L.Weyl : ℂ)⁻¹

end Piece

/-- The Levi terms are grouped up to conjugacy as on pp. 1148 and 1166. -/
structure Family (t : LocalTriplet G) where
  A : TwistedSplitComponent G.α
  [aff : IsAffineHom A.A.toGrp.X.hom]
  laws : DescentLaws.{0}
  I : Type
  [fin : Fintype I]
  P : I → Piece t
  distinct : ∀ i j, (P i).above (P j) → (P j).above (P i) → i = j
  m : I

attribute [instance] Family.aff Family.fin

namespace Family
variable (S : Family t)

def cusp (f : G.tests.Q) : Prop :=
  ∀ i, ¬ IsIso ((S.P i).L.L.levi ≫ (S.P i).L.L.incl) → (S.P i).L.constant S.laws f = 0

def relative (f : G.tests.Q) : Prop :=
  ∀ i, ¬ (S.P i).above (S.P S.m) → (S.P i).L.constant S.laws f = 0

def left (f g : G.tests.Q) : ℂ :=
  ∑ i, (S.P i).weight S.A *
    ∫ a, conj ((S.P i).constant S.laws f a) * (S.P i).diff g a ∂(S.P i).measure

def right (f g : G.tests.Q) : ℂ :=
  ∑ i, (S.P i).weight S.A *
    ∫ a, conj ((S.P i).diff f a) * (S.P i).constant S.laws g a ∂(S.P i).measure

def vanishes (f g : G.tests.Q) : Prop := S.left f g + S.right f g = 0

variable {Z : Type} [TopologicalSpace Z] (q : rationalPoints G.G → Z)

def small (f : G.tests.Q) : Prop :=
  S.relative f ∧ ∃ u ∈ Twisted.tests t q, ∃ c, S.cusp c ∧ f = u + c

/-- The implication needed from the corollary and symmetry remark of X.3.4 after
identification with the geometric expression of X.3.2. -/
def extension : Prop :=
  (∀ f g, S.small q f → S.small q g → S.vanishes f g) →
    ∀ f g, S.relative g → S.vanishes f g

/-- Local interpolation on the elliptic representatives. A test isolating
the distinguished Levi must also be relatively cuspidal. -/
def probes : Prop :=
  ∀ i, ∀ a : ↥(S.P i).E, (S.P i).M.tests.eval a.val.val ≠ 0 →
    ∀ U ∈ 𝓝 a, ∃ (V : Set ↥(S.P i).E) (f : G.tests.Q),
      V ⊆ U ∧ MeasurableSet V ∧ (S.P i).measure.real V ≠ 0 ∧
      f ∈ Twisted.tests t q ∧ (i = S.m → S.relative f) ∧
      (S.P i).constant S.laws f = V.indicator (fun _ => 1) ∧
      ∀ j, j ≠ i → (S.P j).constant S.laws f = 0

end Family

def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F} {t : LocalTriplet G}
    (S : Family t) {Z : Type} [TopologicalSpace Z] (q : rationalPoints G.G → Z),
    S.extension q → S.probes q → (∀ i f, IsLocallyConstant ((S.P i).diff f)) →
    (∀ i, i ≠ S.m → (S.P i).above (S.P S.m) → ∀ f, PadicKey.Agrees (S.P i).C f) →
    (∀ f, S.cusp f → PadicKey.Agrees (S.P S.m).C f) →
    (∀ f ∈ Twisted.tests t q, PadicKey.Agrees (S.P S.m).C f) →
    (∀ f g, S.relative g → S.vanishes f g) ∧
    (∀ i g, S.relative g → ∀ a, (S.P i).diff g a = 0) ∧
    ∀ f a, (S.P S.m).diff f a = 0

#check Piece.weight
#check Family.probes
#check Statement

end Langlands.Stabilization.Local.EllipticPairing
