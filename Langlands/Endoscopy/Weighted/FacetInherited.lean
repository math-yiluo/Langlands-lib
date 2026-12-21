import Langlands.Endoscopy.Weighted.FacetAveraging
import Langlands.Endoscopy.Weighted.FacetNormalization
import Langlands.Endoscopy.Weighted.FacetFixed

/-! # Parahoric averaging for charts inherited from a larger system of words -/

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

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}

omit [FiniteDimensional ℝ V] in
/-- Restriction keeps the character action on the entire torus. -/
theorem Transport.Restricts.bijective_eval {T : Set D.I} {s : Transport T k} {h : T ⊆ R}
    (hr : t.Restricts s h) (hb : Function.Bijective (M.eval t e)) :
    Function.Bijective (M.eval s e) := by
  have hw := funext hr.weight
  cases t
  cases s
  dsimp at hw
  subst_vars
  exact hb

/-- The same Euclidean relative flat and measure occur in the orbital
integral after restriction to the smaller transport. -/
theorem Transport.Restricts.integral_eq {T : Set D.I} {s : Transport T k} {h : T ⊆ R}
    (hr : t.Restricts s h) (hb : Function.Bijective (M.eval t e))
    {L : Chart T P} {N : IntegralModel ↥𝒪[F] F L.G} {j : M.G ⟶ L.G}
    (p : LocalParabolics N j) (z : RationalLie.Space M.G)
    (hz : stabilizer (rationalPoints L.G) (Lie.targetMapLinear j F z) ≤
      (rationalPoints.map j).range)
    (m : OrbitMeasure N (Lie.targetMapLinear j F z)) (f : RationalLie.Space L.G → ℂ) :
    M.integral t e hb T p z hz m f =
      M.integral s e (hr.bijective_eval hb) T p z hz m f := by
  have hw := funext hr.weight
  cases t
  cases s
  dsimp at hw
  subst_vars
  rfl

/-- Data in one field for the group, the embedded rational Levi, and
the base compact defining the heights. -/
structure Inherited (t : Transport R k) (S : Set D.I) (W : Words I)
    (v₀ : ToralPoint D ℚ) (e : V ≃ₗ[ℝ] RealCocharacters D) (P : TameGrading B) where
  C : Chart R P
  M : Chart S P
  f : C.Coordinates
  i : M.G ⟶ C.G
  realizes : C.Realizes t
  words : C.NormalizedBy W
  sub : S ⊆ R
  levi : C.Restricts M sub i
  base : C.Base v₀
  parabolics : LocalParabolics base.model i
  height : Function.Bijective (M.eval t e)

namespace Inherited

variable (Y : Inherited t S W v₀ e P)

/-- The compact acting on the tests is the full fixer at this position.
It has the given finite quotient acting by reduction in every degree. -/
structure At (Y : Inherited t S W v₀ e P) (Z : Residual t v) where
  compact : Compact Y.f Z
  full (g : rationalPoints Y.C.G) : g ∈ compact.K ↔ Y.C.Fixes v g

/-- Inherited of one common correction inside the given group. -/
structure Lower (Y : Inherited t S W v₀ e P) (a : Correction t S) where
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
  base : L.Base v₀
  compact : base.model.integralPoints = Y.base.model.integralPoints.comap (rationalPoints.map l)
  parabolics : LocalParabolics base.model j

variable {Y} {a : Correction t S}

/-- Use the surviving coordinate vectors and the restricted base to
re-enter the same averaging problem inside this Levi. -/
def Lower.inherited (L : Y.Lower a) : Inherited a.transport S W v₀ e P where
  C := L.L
  M := Y.M
  f := L.b
  i := L.j
  realizes := L.realizes
  words := Y.words.restrict L.restricts
  sub := a.contains
  levi := L.retains
  base := L.base
  parabolics := L.parabolics
  height := a.restriction.bijective_eval Y.height

def Lower.term (L : Y.Lower a) : LeviTerm Y.base.model Y.i where
  L := L.L.G
  k := L.l
  j := L.j
  inclusion := L.inclusion
  levi := L.levi
  model := L.base.model
  compact := L.compact
  parabolics := L.parabolics

def Lower.value (L : Y.Lower a) (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints L.L.G) (Lie.targetMapLinear L.j F z) ≤
      (rationalPoints.map L.j).range)
    (m : OrbitMeasure L.base.model (Lie.targetMapLinear L.j F z)) : ℂ :=
  Y.M.integral t e Y.height a.roots L.parabolics z hz m (L.b.inflate L.range_eq a.test)

theorem Lower.value_inherited (L : Y.Lower a) (z : RationalLie.Space Y.M.G)
    (hz : stabilizer (rationalPoints L.L.G) (Lie.targetMapLinear L.j F z) ≤
      (rationalPoints.map L.j).range)
    (m : OrbitMeasure L.base.model (Lie.targetMapLinear L.j F z)) :
    L.value z hz m =
      L.inherited.M.integral a.transport e L.inherited.height a.roots
        L.inherited.parabolics z hz m (L.b.inflate L.range_eq a.test) :=
  a.restriction.integral_eq (L := L.L) Y.height L.parabolics z hz m _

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
      (q : ∀ j, OrbitMeasure (L j).base.model (Lie.targetMapLinear (L j).j F z)),
    U.value z hz m (Z.average φ) - U.value z hz m φ =
      ∑ j, (a j).coefficient * (L j).value z (h j) (q j)

end Inherited

/-- Common parahoric averaging modulo strictly smaller rational Levis. -/
def InheritedAveragingStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → Finite (t.grade v d) →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Z : Residual t v} (U : Y.At Z) (U' : Y'.At Z) (φ : t.grade v d → ℂ),
    ∃ (n : ℕ) (a : Fin n → Correction t S), U.Expands φ a ∧ U'.Expands φ a ∧
      (t.Admissible v₀ 0 → t.Admissible v d →
        ∀ j, (a j).transport.Admissible (a j).position (a j).depth)

namespace Realization

variable {W₀ : Words R} (Y : Realization t S W₀ v₀ e P)

/-- A chart normalized by its own words is a special case. -/
def inherited : Inherited t S W₀ v₀ e P :=
  ⟨Y.C, Y.M, Y.f, Y.i, Y.realizes, Y.words.normalizedBy, Y.sub,
    Y.levi, Y.base, Y.parabolics, Y.height⟩

variable {Y} {Z : Residual t v} {a : Correction t S}

def At.inherited (U : Y.At Z) : Y.inherited.At Z :=
  ⟨U.compact, U.full⟩

/-- Forget the special point data on the lower group, keeping its model. -/
def ofInheritedLower (Y : Realization t S W₀ v₀ e P) (L : Y.inherited.Lower a) : Y.Lower a :=
  ⟨L.L, L.b, L.j, L.l, L.inclusion, L.levi, L.realizes, L.restricts,
    L.retains, L.coords, L.range_eq, L.base.model, L.compact, L.parabolics⟩

theorem At.expands_of_inherited {U : Y.At Z} {φ : t.grade v d → ℂ}
    {n : ℕ} {a : Fin n → Correction t S} (h : U.inherited.Expands φ a) : U.Expands φ a := by
  obtain ⟨L, hL⟩ := h
  exact ⟨fun j => Y.ofInheritedLower (L j), hL⟩

end Realization

/-- Specialize to the case where both ambient charts use the words directly. -/
theorem averaging_of_inherited (h : InheritedAveragingStatement.{i,x,y,r,u,u',w}) :
    AveragingStatement.{i,x,y,r,u,u',w} := by
  intro D R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he h₀ hv hd Y Y' Z U U' φ
  obtain ⟨n, a, h₁, h₂, _⟩ := h hp hr he h₀ hv hd U.inherited U'.inherited φ
  exact ⟨n, a, U.expands_of_inherited h₁, U'.expands_of_inherited h₂⟩

end Langlands.Endoscopy.Weighted.Facet
