import Langlands.Stabilization.Geometric.MWOrdinaryHyperspecial

/-! # Weighted transport from orbital integrals and limits -/

noncomputable section

open MeasureTheory Filter Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj Classical Topology

namespace Langlands.Stabilization

open Langlands.Stabilization.Geometric Descent.GeometricCoefficients.Input

namespace Geometric.WeightedOrbital

variable {G : Type} [Group G]

/-- Coordinates of a weighted integral on a left coset space. -/
structure Row (G : Type) [Group G] where
  element : G
  H : Subgroup G
  central : ∀ h ∈ H, h * element = element * h
  measurable : MeasurableSpace (Quotient (QuotientGroup.rightRel H))
  measure : @Measure _ measurable
  disc : ℝ
  nonneg : 0 ≤ disc
  weight : Quotient (QuotientGroup.rightRel H) → ℝ

namespace Row

variable (R : Row G)

abbrev Q := Quotient (QuotientGroup.rightRel R.H)

def proj (x : G) : R.Q := Quotient.mk _ x

def orbit (q : R.Q) : G := q.out⁻¹ * R.element * q.out

def integrand (f : G → ℂ) (q : R.Q) : ℂ := f (R.orbit q) * R.weight q

def value (f : G → ℂ) : ℂ :=
  letI := R.measurable
  (Real.sqrt R.disc : ℂ) * ∫ q, R.integrand f q ∂R.measure

def Defined (f : G → ℂ) : Prop :=
  letI := R.measurable
  Integrable (R.integrand f) R.measure

/-- Data on the two quotient spaces before any integration. -/
structure Transport (R' : Row G) (a : G ≃* G) where
  point : R'.element = a R.element
  disc : R'.disc = R.disc
  e : @MeasurableEquiv R.Q R'.Q R.measurable R'.measurable
  quotient : ∀ x, e (R.proj x) = R'.proj (a x)
  measure : letI := R.measurable
            letI := R'.measurable
            MeasurePreserving e R.measure R'.measure
  weight : ∀ q, R'.weight (e q) = R.weight q

end Row

/-- Simultaneous finite combinations of orbital integrals, possibly
varying along a nontrivial filter for singular terms. -/
structure IntegralFamily (a : G ≃* G) where
  parameter : Type
  along : Filter parameter
  nontrivial : along.NeBot
  index : parameter → Type
  finite : ∀ t, Fintype (index t)
  coeff : ∀ t, index t → ℂ
  left : ∀ t, index t → Row G
  right : ∀ t, index t → Row G
  data : ∀ t j, (left t j).Transport (right t j) a

namespace IntegralFamily

variable {a : G ≃* G} (L : IntegralFamily a)

def sum (r : ∀ t, L.index t → Row G) (f : G → ℂ) (t : L.parameter) : ℂ :=
  letI := L.finite t
  ∑ j, L.coeff t j * (r t j).value f

def Evaluates (r : ∀ t, L.index t → Row G) (f : G → ℂ) (z : ℂ) : Prop :=
  (∀ t j, (r t j).Defined f) ∧ Tendsto (L.sum r f) L.along (𝓝 z)

def functional (r : ∀ t, L.index t → Row G) (f : G → ℂ) : ℂ :=
  limUnder L.along (L.sum r f)

end IntegralFamily
end Geometric.WeightedOrbital

namespace Descent.GeometricCoefficients.Input

open Geometric.WeightedOrbital

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    (U : ∀ v : ↥(added V W), Units v.val)

abbrev PointTuple := ∀ v, rationalPoints (U v).G

def tupleAction : PointTuple U ≃* PointTuple U :=
  MulEquiv.piCongrRight fun v => (U v).D.hp.innerAction.pointAut _ (U v).m

def productTest (f : ∀ v, rationalPoints (U v).G → ℂ) (x : PointTuple U) : ℂ :=
  ∏ v, f v (x v)

/-- Quotient integrals for the two expansions on the actual unit tests. -/
structure IntegralTransport (base : ∀ v : ↥(added V W), Units v.val)
    {X : UnramifiedLeviSystem.{0,0,0}} {I Λ : Type} (P : X.EllipticTable I Λ)
    {t : ∀ r, X.endo r → ℂ} (E : X.Expansion) (E' : (X.withTransferred t).Expansion) where
  Y : X.Pair → ∀ v : ↥(added V W), Units v.val
  ambient : ∀ j, Y (P.pair j) = base
  auxiliary : ∀ r, r ∉ Set.range P.pair → ∀ v, (Y r v).Carries ∧ (Y r v).OpenTarget
  τ : ∀ r, E'.classes r ≃ E.classes r
  factor : ∀ r l k, E'.factor r l k = E.factor r l (τ r k)
  rows : ∀ r, E'.classes r → IntegralFamily (tupleAction (Y r))
  first : ∀ r k, (rows r k).Evaluates (rows r k).left
    (productTest (Y r) fun v => (Y r v).first) (E.weighted r (τ r k))
  second : ∀ r k, (rows r k).Evaluates (rows r k).right
    (productTest (Y r) fun v => (Y r v).second) (E'.weighted r k)

end Descent.GeometricCoefficients.Input

/-- The change of variables on test tuples for the functionals given by
the two families of quotient integrals. -/
def MWWeightedTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    {base : ∀ v : ↥(added V W), Units v.val} {X : UnramifiedLeviSystem.{0,0,0}}
    {I Λ : Type} {P : X.EllipticTable I Λ} {t : ∀ r, X.endo r → ℂ}
    {E : X.Expansion} {E' : (X.withTransferred t).Expansion}
    (L : IntegralTransport base P E E'),
    ∃ H : WeightedTransport base P E E', H.Y = L.Y ∧ H.τ = L.τ ∧
      HEq H.J (fun r k f => (L.rows r ((L.τ r).symm k)).functional
        (L.rows r ((L.τ r).symm k)).left (productTest (L.Y r) f)) ∧
      HEq H.J' (fun r k f => (L.rows r k).functional
        (L.rows r k).right (productTest (L.Y r) f))

end Langlands.Stabilization
