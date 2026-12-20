import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.Endoscopy.Tempered.CycleDescentStatement
import Langlands.TraceFormula.PiTwistedOrbitalProduct

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Tempered.DirectProduct
open Langlands.GroupScheme SimultaneousTransfer TraceFormula

universe u v w z

/-- Quasi-split source with twist, endoscopic group and auxiliary extension.
The geometric chart is supplied in coordinates adapted to the datum. -/
structure Geometry (F : Type u) [Field F] where
  G : GroupScheme (Spec (CommRingCat.of F))
  H : GroupScheme (Spec (CommRingCat.of F))
  J : GroupScheme (Spec (CommRingCat.of F))
  [ag : IsAffineHom G.X.hom]
  [ah : IsAffineHom H.X.hom]
  [aj : IsAffineHom J.X.hom]
  [fg : LocallyOfFiniteType G.X.hom]
  [fh : LocallyOfFiniteType H.X.hom]
  [fj : LocallyOfFiniteType J.X.hom]
  qs : IsQuasiSplit G
  θ : G ≅ G
  outer : FiniteGeometricOuterOrder θ
  norm : NormData θ (Iso.refl H)
  aux : Auxiliary (Iso.refl H) (Iso.refl J)
  lifts : Function.Surjective aux.project

attribute [instance] Geometry.ag Geometry.ah Geometry.aj Geometry.fg Geometry.fh Geometry.fj

/-- Test commutation on the full group of stabilizing points. -/
def AbelianStabilizer {A : Type*} [Group A] (θ : A →* A) (p : A) : Prop :=
  ∀ x ∈ twistedCentralizer θ p, ∀ y ∈ twistedCentralizer θ p, x * y = y * x

variable {F : Type u} [Field F] {I : Type v}
namespace Geometry
variable (d : Geometry F)

abbrev source := rationalPoints d.G
abbrev target := rationalPoints d.J
abbrev aut := rationalPoints.mapEquiv d.θ
abbrev geom := rationalPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj d.G)
abbrev geomH := rationalPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj d.H)
abbrev geomJ := rationalPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj d.J)
abbrev geomAut := (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso d.θ
abbrev geomId (A : GroupScheme (Spec (CommRingCat.of F))) :=
  (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso (Iso.refl A)
abbrev geomTwist := (rationalPoints.mapEquiv d.geomAut).toMonoidHom
abbrev extend := baseChangeBasePoint (toAlgebraicClosure F) d.G
abbrev liftJ := baseChangeBasePoint (toAlgebraicClosure F) d.J
abbrev projected (y₀ : d.target) := baseChangeBasePoint (toAlgebraicClosure F) d.H (d.aux.project y₀)

/-- The single-factor geometric norm class property, restricted to this chart. -/
def UniqueClass : Prop :=
  ∀ y p q, d.norm.chart.Related y p → d.norm.chart.Related y q →
    ∃ x, (rationalTwist d.geomAut).conj x p = q

/-- Strong G-regularity is tested over the algebraic closure, even for a non-norm. -/
def Strong (y₀ : d.target) : Prop :=
  ∃ p, d.norm.chart.Related (d.projected y₀) p ∧ AbelianStabilizer d.geomTwist p

abbrev index := {y₀ : d.target // d.Strong y₀}

def Matches (y₀ : d.target) (δ : d.source) : Prop := d.norm.Related (d.aux.project y₀) δ

def Stable (y₀ y : d.target) : Prop := geometricConjugate (Iso.refl d.J) y₀ y

end Geometry

variable (D : I → Geometry F)

/-- Two orbit equations in the product, with a common point of the product torus. -/
def productChart (y : ∀ i, (D i).geomH) (p : ∀ i, (D i).geom) : Prop :=
  ∃ (t : ∀ i, rationalPoints (D i).norm.chart.P.torus.toGrp)
    (x : ∀ i, (D i).geom) (z : ∀ i, (D i).geomH),
    (fun i => (rationalTwist (D i).geomAut).conj (x i)
      ((D i).norm.chart.sourceT (t i) * (D i).norm.chart.e)) = p ∧
    (fun i => (rationalTwist (Geometry.geomId (D i).H)).conj (z i)
      ((D i).norm.chart.targetT ((D i).norm.chart.ξPoints (t i)) * (D i).norm.chart.e')) = y

def productStrong (y₀ : ∀ i, (D i).target) : Prop :=
  ∃ p, productChart D (fun i => (D i).projected (y₀ i)) p ∧
    AbelianStabilizer (piTwist fun i => (D i).geomTwist) p

def productMatches (y₀ : ∀ i, (D i).target) (δ : ∀ i, (D i).source) : Prop :=
  productChart D (fun i => (D i).projected (y₀ i)) (fun i => (D i).extend (δ i))

def productStable (y₀ y : ∀ i, (D i).target) : Prop :=
  ∃ x : ∀ i, (D i).geomJ, (fun i => (rationalTwist (Geometry.geomId (D i).J)).conj (x i)
    ((D i).liftJ (y₀ i))) = fun i => (D i).liftJ (y i)

def productTwistedStable (δ δ' : ∀ i, (D i).source) : Prop :=
  ∃ x : ∀ i, (D i).geom, (fun i => (rationalTwist (D i).geomAut).conj (x i)
    ((D i).extend (δ i))) = fun i => (D i).extend (δ' i)

abbrev values (y₀ : ∀ i, (D i).index) : ∀ i, (D i).target := fun i => (y₀ i).val

/-- Rational class lists for all strongly G-regular parameters. -/
def ClassLists {R : ∀ i, (D i).index → Type w} {S : ∀ i, (D i).index → Type z}
    (r : ∀ i y₀, R i y₀ → (D i).source) (s : ∀ i y₀, S i y₀ → (D i).target) : Prop :=
  (∀ i, IsClassSystem (D i).aut.toMonoidHom
    (fun y₀ : (D i).index => (D i).Matches y₀.val) (r i)) ∧
  (∀ i, IsClassSystem (MonoidHom.id _) (fun y₀ : (D i).index => (D i).Stable y₀.val) (s i))

def ProductLists {R : ∀ i, (D i).index → Type w} {S : ∀ i, (D i).index → Type z}
    (r : ∀ i y₀, R i y₀ → (D i).source) (s : ∀ i y₀, S i y₀ → (D i).target) : Prop :=
  IsClassSystem (R := fun y₀ => ∀ i, R i (y₀ i)) (piTwist fun i => (D i).aut.toMonoidHom)
    (fun y₀ => productMatches D (values D y₀)) (fun y₀ a i => r i (y₀ i) (a i)) ∧
  IsClassSystem (R := fun y₀ => ∀ i, S i (y₀ i)) (MonoidHom.id _)
    (fun y₀ => productStable D (values D y₀)) (fun y₀ a i => s i (y₀ i) (a i)) ∧
  ∀ y₀ : ∀ i, (D i).index,
    (¬ ∃ δ, productMatches D (values D y₀) δ) ↔ ∃ i, IsEmpty (R i (y₀ i))

/-- Geometric and rational classes for the product chart in point coordinates. -/
def NormProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {I : Type v} [Fintype I]
    (D : I → Geometry F), (∀ i, (D i).UniqueClass) →
    (∀ y p, productChart D y p ↔ ∀ i, (D i).norm.chart.Related (y i) (p i)) ∧
    (∀ p, AbelianStabilizer (piTwist fun i => (D i).geomTwist) p ↔
      ∀ i, AbelianStabilizer (D i).geomTwist (p i)) ∧
    (∀ y₀, productStrong D y₀ ↔ ∀ i, (D i).Strong (y₀ i)) ∧
    (∀ y₀ δ, productMatches D y₀ δ ↔ ∀ i, (D i).Matches (y₀ i) (δ i)) ∧
    (∀ y₀ y, productStable D y₀ y ↔ ∀ i, (D i).Stable (y₀ i) (y i)) ∧
    (∀ δ δ', productTwistedStable D δ δ' ↔ ∀ i, geometricConjugate (D i).θ (δ i) (δ' i)) ∧
    (∀ y₀ δ, productMatches D y₀ δ → ∀ δ',
      productMatches D y₀ δ' ↔ productTwistedStable D δ δ') ∧
    ∀ {R : ∀ i, (D i).index → Type w} {S : ∀ i, (D i).index → Type z}
      [∀ i y₀, Fintype (R i y₀)] [∀ i y₀, Fintype (S i y₀)]
      (r : ∀ i y₀, R i y₀ → (D i).source) (s : ∀ i y₀, S i y₀ → (D i).target),
      ClassLists D r s → ProductLists D r s

end Langlands.Endoscopy.Tempered.DirectProduct
