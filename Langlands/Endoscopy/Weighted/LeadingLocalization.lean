import Langlands.Endoscopy.Weighted.FacetInherited
import Langlands.Endoscopy.Weighted.FacetRechart
import Langlands.Endoscopy.Weighted.LeadingDiscriminant
import Langlands.GroupScheme.Lie.SemisimpleCentralizerSmooth

/-! # Localization of an invariant weighted Lie orbital integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}

/-- A common summand with one centralizer test and finitely many tests on
proper intermediate rational Levis of that centralizer. -/
structure LeadingBlock (t : Transport R k) (S : Set D.I) where
  position : ToralPoint D ℚ
  depth : ℚ
  admissible : t.Admissible position depth
  finite : Finite (t.grade position depth)
  test : t.grade position depth → ℂ
  coefficient : ℂ
  count : ℕ
  lower : Fin count → Correction t S
  lower_admissible (j : Fin count) :
    (lower j).transport.Admissible (lower j).position (lower j).depth

namespace Inherited

local notation "Ω" => SeparableClosure F

/-- Rational Levi vectors in the chart transported to the orbit torus. -/
structure LeadingInput (Y : Inherited t S W v₀ e P) (d : ℚ)
    (Z : ToralPoint D (AlgebraicClosure k)) where
  g : GeometricLie.Points Ω Y.M.G
  z : RationalLie.Space Y.M.G
  x : RationalLie.Space Y.M.G
  toral : ∃ Z₀ X₀ : ToralPoint D B.tameField, LeadingPair P.graded R Z₀ X₀ d Z ∧
    (GeometricLie.extend Ω Y.M.G z).val = (Y.M.rechart g).expand (B.geometricPoint Z₀, 0) ∧
    (GeometricLie.extend Ω Y.M.G x).val = (Y.M.rechart g).expand (B.geometricPoint X₀, 0)
  stabilizes : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F (z + x)) ≤
    (rationalPoints.map Y.i).range
  measure : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F (z + x))

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}

/-- The two actual leading centralizers and their common maximal torus,
identified with the input orbit torus on all toral vectors. -/
structure Centralized (o : Y.LeadingInput d Z) (u : Transport T k) (w₀ : ToralPoint D ℚ) where
  H : Inherited u (S ∩ T) W w₀ e P
  j : H.C.G ⟶ Y.C.G
  i : H.M.G ⟶ Y.M.G
  square : H.i ≫ j = i ≫ Y.i
  ambient_closed : IsClosedSubgroup j
  levi_closed : IsClosedSubgroup i
  ambient : (Lie.elementCentralizer Y.C.G (Lie.targetMapLinear Y.i F o.z).toMul).IsRepresentedBy j
  levi : (Lie.elementCentralizer Y.M.G o.z.toMul).IsRepresentedBy i
  h : GeometricLie.Points Ω H.M.G
  torus (X : ToralPoint D Ω) : Lie.targetMapLinear i Ω ((H.M.rechart h).expand (X, 0)) =
    (Y.M.rechart o.g).expand (X, 0)
  y : RationalLie.Space H.M.G
  residual : Lie.targetMapLinear i F y = o.x
  stabilizes : stabilizer (rationalPoints H.C.G) (Lie.targetMapLinear H.i F y) ≤
    (rationalPoints.map H.i).range
  measure : OrbitMeasure H.base.model (Lie.targetMapLinear H.i F y)

variable {o : Y.LeadingInput d Z} {u : Transport T k} {w₀ : ToralPoint D ℚ}

/-- Evaluation of one common summand with local groups and orbit measures. -/
def Centralized.Evaluates (A : Centralized o u w₀) (a : LeadingBlock u (S ∩ T)) (b : ℂ) : Prop :=
  ∃ (h : (A.H.f.leading a.position a.depth).range = u.grade a.position a.depth)
    (L : ∀ j, A.H.Lower (a.lower j))
    (hl : ∀ j, stabilizer (rationalPoints (L j).L.G) (Lie.targetMapLinear (L j).j F A.y) ≤
      (rationalPoints.map (L j).j).range)
    (m : ∀ j, OrbitMeasure (L j).base.model (Lie.targetMapLinear (L j).j F A.y)),
    b = a.coefficient * A.H.M.integral u e A.H.height T A.H.parabolics A.y A.stabilizes
      A.measure (A.H.f.inflate h a.test) +
      ∑ j, (a.lower j).coefficient * (L j).value A.y (hl j) (m j)

/-- An identity of actual weighted integrals in one field. -/
def Centralized.Expands (A : Centralized o u w₀) {J : Residual t v} (U : Y.At J)
    (φ : t.grade v d → ℂ) {n : ℕ} (a : Fin n → LeadingBlock u (S ∩ T)) : Prop :=
  ∃ b : Fin n → ℂ, (∀ j, A.Evaluates (a j) (b j)) ∧
    U.value (o.z + o.x) o.stabilizes o.measure φ = ∑ j, b j

end Inherited

/-- Localization with common coefficients for invariant grade tests when
at least one absolute root is lost. -/
def LeadingLocalizationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Admissible v₀ 0 → t.Admissible v d → Finite (t.grade v d) →
  ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    {Z : ToralPoint D (AlgebraicClosure k)}, remainingRoots R Z ⊂ R →
  ∀ (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z), Y.M.PairedTransporters Y'.M o.g o'.g →
  ∀ {J : Residual t v} (U : Y.At J) (U' : Y'.At J) (φ : t.grade v d → ℂ),
    (∀ (h : J.H) x, φ (h • x) = φ x) →
    ∃ (u : Transport (remainingRoots R Z) k) (w₀ : ToralPoint D ℚ)
      (H : Inherited.Centralized o u w₀) (H' : Inherited.Centralized o' u w₀),
      u.Invariant e ∧ u.Admissible w₀ 0 ∧ H.H.M.PairedTransporters H'.H.M H.h H'.h ∧
      ∃ (n : ℕ) (a : Fin n → LeadingBlock u (S ∩ remainingRoots R Z)),
        H.Expands U φ a ∧ H'.Expands U' φ a

end Langlands.Endoscopy.Weighted.Facet
