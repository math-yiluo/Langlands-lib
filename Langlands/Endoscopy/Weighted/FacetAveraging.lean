import Langlands.Endoscopy.Weighted.FacetBase
import Langlands.Endoscopy.Weighted.FacetHeight
import Langlands.Endoscopy.Weighted.FacetCompact
import Langlands.Endoscopy.Weighted.FacetRestriction
import Langlands.Endoscopy.Weighted.LeviTerm
import Langlands.Endoscopy.Weighted.WeightedFacetIndependence

/-! # Parahoric averaging with common lower Levi tests -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words R}

/-- Average on the common finite grade. Inversion of the averaging
variable has no effect, so the action is written on the argument. -/
def Residual.average (Z : Residual t v) (φ : t.grade v d → ℂ) : t.grade v d → ℂ :=
  letI := Fintype.ofFinite Z.H
  fun a => (Fintype.card Z.H : ℂ)⁻¹ * ∑ g : Z.H, φ (g • a)

/-- One summand of the correction, specified entirely over the common
datum and residue field. The same Levi may occur at several positions. -/
structure Correction (t : Transport R k) (S : Set D.I) where
  roots : Set D.I
  contains : S ⊆ roots
  proper : roots ⊂ R
  transport : Transport roots k
  restriction : t.Restricts transport proper.le
  position : ToralPoint D ℚ
  fixed : transport.Position position
  depth : ℚ
  finite : Finite (transport.grade position depth)
  test : transport.grade position depth → ℂ
  coefficient : ℂ

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {M : Chart S P}

/-- Pull back under the coordinate quotient, extending by zero. -/
def Chart.Coordinates.inflate (f : C.Coordinates)
    (h : (f.leading v d).range = t.grade v d) (φ : t.grade v d → ℂ)
    (X : RationalLie.Space C.G) : ℂ := by
  classical
  exact if hx : X ∈ f.lattice v d then φ (f.reduce v d t h.le ⟨X, hx⟩) else 0

/-- An individual rational Levi orbit with geometric toral parameter
regular on all the ambient roots. -/
def Chart.RegularIn (M : Chart S P) (R : Set D.I) (z : RationalLie.Space M.G) : Prop :=
  ∃ (X : ToralPoint D (SeparableClosure F)) (g : GeometricLie.Points (SeparableClosure F) M.G),
    (∀ a : R, X (D.datum.root a) ≠ 0) ∧
    adjoint M.G (SeparableClosure F) g (GeometricLie.extend (SeparableClosure F) M.G z).val =
      M.expand (X, 0)

/-- Data in one field for the group, the embedded rational Levi, and
the base compact defining the heights. -/
structure Realization (t : Transport R k) (S : Set D.I) (W : Words R)
    (v₀ : ToralPoint D ℚ) (e : V ≃ₗ[ℝ] RealCocharacters D) (P : TameGrading B) where
  C : Chart R P
  M : Chart S P
  f : C.Coordinates
  i : M.G ⟶ C.G
  realizes : C.Realizes t
  words : C.FromWords W
  sub : S ⊆ R
  levi : C.Restricts M sub i
  base : C.Base v₀
  parabolics : LocalParabolics base.model i
  height : Function.Bijective (M.eval t e)

namespace Realization

variable (Y : Realization t S W v₀ e P)

/-- The compact acting on the tests is the full fixer at this position.
It has the given finite quotient acting by reduction in every degree. -/
structure At (Y : Realization t S W v₀ e P) (Z : Residual t v) where
  compact : Compact Y.f Z
  full (g : rationalPoints Y.C.G) : g ∈ compact.K ↔ Y.C.Fixes v g

/-- Realization of one common correction inside the given group. -/
structure Lower (Y : Realization t S W v₀ e P) (a : Correction t S) where
  L : Chart a.roots P
  b : L.Coordinates
  j : Y.M.G ⟶ L.G
  l : L.G ⟶ Y.C.G
  inclusion : j ≫ l = Y.i
  levi : ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (q : Q ⟶ Y.C.G) (i : L.G ⟶ Q),
    IsParabolicSubgroup q ∧ IsRationalLeviSubgroup i ∧ i ≫ q = l
  realizes : L.Realizes a.transport
  restricts : Y.C.Restricts L a.proper.le l
  retains : L.Restricts Y.M a.contains j
  coords : Y.f.Restricts b a.proper.le l
  range_eq : (b.leading a.position a.depth).range = a.transport.grade a.position a.depth
  model : IntegralModel ↥𝒪[F] F L.G
  compact : model.integralPoints = Y.base.model.integralPoints.comap (rationalPoints.map l)
  parabolics : LocalParabolics model j

variable {Y} {a : Correction t S}

def Lower.term (L : Y.Lower a) : LeviTerm Y.base.model Y.i where
  L := L.L.G
  k := L.l
  j := L.j
  inclusion := L.inclusion
  levi := L.levi
  model := L.model
  compact := L.compact
  parabolics := L.parabolics

def Lower.value (L : Y.Lower a) (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints L.L.G) (Lie.targetMapLinear L.j F z) ≤
      (rationalPoints.map L.j).range)
    (m : OrbitMeasure L.model (Lie.targetMapLinear L.j F z)) : ℂ :=
  Y.M.integral t e Y.height a.roots L.parabolics z hz m (L.b.inflate L.range_eq a.test)

variable {Z : Residual t v}

/-- Evaluation against the full ambient hull weight at the chosen base. -/
def At.value (U : Y.At Z) (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z)) (φ : t.grade v d → ℂ) : ℂ :=
  Y.M.integral t e Y.height R Y.parabolics z hz m (Y.f.inflate (U.compact.range_eq d) φ)

/-- The lower groups and their models can be chosen before the orbit.
Each stabilizer quotient uses its own compatible measure. -/
def At.Expands (U : Y.At Z) (φ : t.grade v d → ℂ) {n : ℕ}
    (a : Fin n → Correction t S) : Prop :=
  ∃ L : ∀ j, Y.Lower (a j),
    ∀ z : RationalLie.Space Y.M.G, Y.M.RegularIn R z →
    ∀ (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
      (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z)),
    ∃ (h : ∀ j, stabilizer (rationalPoints (L j).L.G) (Lie.targetMapLinear (L j).j F z) ≤
      (rationalPoints.map (L j).j).range)
      (q : ∀ j, OrbitMeasure (L j).model (Lie.targetMapLinear (L j).j F z)),
    U.value z hz m (Z.average φ) - U.value z hz m φ =
      ∑ j, (a j).coefficient * (L j).value z (h j) (q j)

end Realization

/-- Common parahoric averaging modulo strictly smaller rational Levis. -/
def AveragingStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words R} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → Finite (t.grade v d) →
    ∀ {Y : Realization t S W v₀ e P} {Y' : Realization t S W v₀ e P'}
      {Z : Residual t v} (U : Y.At Z) (U' : Y'.At Z) (φ : t.grade v d → ℂ),
    ∃ (n : ℕ) (a : Fin n → Correction t S), U.Expands φ a ∧ U'.Expands φ a

end Langlands.Endoscopy.Weighted.Facet
