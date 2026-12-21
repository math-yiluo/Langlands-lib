import Langlands.Endoscopy.Weighted.FacetMean
import Langlands.Endoscopy.Weighted.FacetLeviBase

/-! # Descent of the translated face weight with varying test -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {s : Transport T k}
  {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
  {J : Y.Parabolic T q}

/-- Realize the test at the position in the Levi of the face. -/
structure Slice (J : Y.Parabolic T q) (s : Transport T k) (v : ToralPoint D ℚ) (d : ℚ) where
  restriction : t.Restricts s J.sub
  realizes : J.L.Realizes s
  b : J.L.Coordinates
  coords : Y.f.Restricts b J.sub J.l
  range_eq : (b.leading v d).range = s.grade v d
  special : J.L.Special v₀
  points (g : rationalPoints J.L.G) : g ∈ J.model.integralPoints ↔ J.L.Fixes v₀ g
  parabolics : LocalParabolics J.model J.j

namespace Slice

/-- Supply the special base fields from restriction to a rational Levi. -/
def ofLeviBase (h : LeviBaseStatement.{i,x,y,r,u}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hv : t.Position v₀) (hs : t.Restricts s J.sub) (hl : J.L.Realizes s)
    (b : J.L.Coordinates) (hb : Y.f.Restricts b J.sub J.l)
    (he : (b.leading v d).range = s.grade v d) (p : LocalParabolics J.model J.j) :
    J.Slice s v d := by
  have h₀ := h hp hr hv Y.realizes Y.words J.restricts
    ⟨J.Q.P, J.Q.p, J.Q.l, J.Q.parabolic, J.Q.levi, J.Q.inclusion⟩ Y.base
  exact ⟨hs, hl, b, hb, he, h₀.choose.special, fun g => by
    rw [← h₀.choose.points, h₀.choose_spec, J.compact], p⟩

variable (L : J.Slice s v d)

def base : J.L.Base v₀ := ⟨J.model, L.special, L.points⟩

def inherited : Inherited s S W v₀ e P where
  C := J.L
  M := Y.M
  f := L.b
  i := J.j
  realizes := L.realizes
  words := Y.words.restrict J.restricts
  sub := J.contains
  levi := J.retains
  base := L.base
  parabolics := L.parabolics
  height := L.restriction.bijective_eval Y.height

/-- If the face is proper, its top test contributes a correction to the
ambient formula. The transport and position are common to both fields. -/
def correction (h : T ⊂ R) (hs : t.Restricts s h.le) (hv : t.Position v)
    (hd : Finite (s.grade v d)) (hm : S ⊆ T) (φ : s.grade v d → ℂ) (c : ℂ) :
    Correction t S :=
  ⟨T, hm, h, s, hs, v, hs.position hv, d, hd, φ, c⟩

def lower (h : T ⊂ R) (hv : t.Position v) (hd : Finite (s.grade v d))
    (φ : s.grade v d → ℂ) (c : ℂ) :
    Y.Lower (correction h L.restriction hv hd J.contains φ c) where
  L := J.L
  b := L.b
  j := J.j
  l := J.l
  inclusion := J.inclusion
  levi := ⟨J.Q.P, J.Q.p, J.Q.l, J.Q.parabolic, J.Q.levi, J.Q.inclusion⟩
  realizes := L.realizes
  restricts := J.restricts
  retains := J.retains
  coords := L.coords
  range_eq := L.range_eq
  base := L.base
  compact := J.compact
  parabolics := L.parabolics

variable (z : RationalLie.Space Y.M.G)
  (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
  (m : OrbitMeasure J.model (J.point z))

def value (φ : s.grade v d → ℂ) : ℂ :=
  Y.M.integral t e Y.height T L.parabolics z hz m (L.b.inflate L.range_eq φ)

theorem lower_value (h : T ⊂ R) (hv : t.Position v) (hd : Finite (s.grade v d))
    (φ : s.grade v d → ℂ) (c : ℂ) :
    (L.lower h hv hd φ c).value z hz m = L.value z hz m φ := rfl

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints Y.C.G) := borel _
private local instance bs : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
private local instance tg : IsTopologicalGroup (rationalPoints J.L.G) :=
  rationalPoint_isTopologicalGroup F J.L.G
private local instance qm : MeasurableSpace (LeftQuotient (J.centralizer z)) := borel _
private local instance rm : MeasurableSpace (t.relative e S T) := borel _
private local instance rb : BorelSpace (t.relative e S T) := ⟨rfl⟩

/-- Translate the face weight by `x`, keeping the argument of the
inflated Levi test unchanged. -/
def shifted (x : rationalPoints Y.C.G) (φ : s.grade v d → ℂ) : ℂ :=
  weightedLieIntegral F (rationalPoints J.L.G) (J.point z) m.ν volume
    (J.vertices z hz x) (L.b.inflate L.range_eq φ)

variable (U : Y.At Z) (i : U.Inclusion U₀)
  (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)

/-- The normalized integral in §5.3(ii). -/
def integral : ℂ := by
  classical
  exact U.volume⁻¹ • (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
    if hx : x ∈ U.compact.K then
      L.shifted z hz m x (ψ (J.heightVector x) (i.action d ⟨x, hx⟩))
    else 0 ∂(RationalLie.groupHaar Y.base.model))

theorem integral_const (φ : s.grade v d → ℂ) :
    L.integral z hz m U i (fun _ _ => φ) =
      U.volume⁻¹ • (∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
        L.shifted z hz m x φ ∂(RationalLie.groupHaar Y.base.model)) := by
  unfold integral
  congr 1
  apply setIntegral_congr_fun U.compact.isOpen.measurableSet
  intro x hx
  exact dite_eq_left hx

end Slice

variable (J : Y.Parabolic T q) (U : Y.At Z) (i : U.Inclusion U₀)
  (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)

def meanTest (a : s.grade v d) : ℂ :=
  J.mean U i d (fun H σ => ψ H σ a)

omit [FiniteDimensional ℝ V] in
theorem meanTest_const (φ : s.grade v d → ℂ) :
    J.meanTest U i (fun _ _ => φ) = φ :=
  funext fun a => J.mean_const U i d (φ a)

variable {J}

/-- All lower data are chosen before the orbit and its measure vary. -/
def Slice.Descends (L : J.Slice s v d) (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)
    {n : ℕ} (a : Fin n → Correction t S) : Prop :=
  ∃ D : ∀ j, Y.Lower (a j),
    ∀ z : RationalLie.Space Y.M.G, Y.M.RegularIn R z →
    ∀ (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
      (m : OrbitMeasure J.model (J.point z)),
    ∃ (h : ∀ j, stabilizer (rationalPoints (D j).L.G) (Lie.targetMapLinear (D j).j F z) ≤
        (rationalPoints.map (D j).j).range)
      (m' : ∀ j, OrbitMeasure (D j).base.model (Lie.targetMapLinear (D j).j F z)),
    L.integral z hz m U i ψ - L.value z hz m (J.meanTest U i ψ) =
      ∑ j, (a j).coefficient * (D j).value z (h j) (m' j)

end Inherited.Parabolic

/-- The varying-test induction of Waldspurger C §5.3, for an action on
a grade which may come from a larger group. -/
def FaceAverageStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {s : Transport T k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v → Finite (t₀.grade v d) →
    t.Invariant e → t.Position v₀ → t.Position v → Finite (t.grade v d) →
    Finite (s.grade v d) →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      {J : Y.Parabolic T q} {J' : Y'.Parabolic T q}
      (L : J.Slice s v d) (L' : J'.Slice s v d)
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀')
      (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ),
    J.meanTest U i ψ = J'.meanTest U' i' ψ ∧
    ∃ (n : ℕ) (a : Fin n → Correction t S),
      (∀ j, (a j).roots ⊂ T) ∧ L.Descends U i ψ a ∧ L'.Descends U' i' ψ a ∧
      (t.Admissible v₀ 0 → t.Admissible v d →
        ∀ j, (a j).transport.Admissible (a j).position (a j).depth)

end Langlands.Endoscopy.Weighted.Facet
