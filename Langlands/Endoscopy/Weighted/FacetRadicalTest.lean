import Langlands.Endoscopy.Weighted.FacetFaceAverage
import Langlands.Endoscopy.Weighted.FacetRadicalIntegral
import Langlands.Endoscopy.Weighted.FacetPullback

/-! # From the radical Jacobian to the finite Levi test -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {s : Transport T k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

/-- The Levi test including the change of volume from depth zero. -/
def Transport.radicalTest (t : Transport R k) (s : Transport T k) (h : T ⊆ R)
    (w : D.X →ₗ[ℤ] ℤ) (v : ToralPoint D ℚ) (d : ℚ) (c : ℕ) [Finite (t.grade v d)]
    (φ : t.grade v d → ℂ) (a : s.grade v d) : ℂ :=
  (t.radicalRatio w v d c : ℂ) * t.radicalAverage s h w v d φ a

namespace Inherited.Parabolic

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  (J : Y.Parabolic T q) (U : Y.At Z)

private local instance pt : TopologicalSpace (rationalPoints J.U) :=
  rationalPointTopology F J.U.X
private local instance ms : MeasurableSpace (rationalPoints J.U) := borel _

/-- A cocharacter realizing the radical, a grid and a normalized change
of variables from group to Lie algebra. -/
structure RadicalMeasure (w : D.X →ₗ[ℤ] ℤ) (d : ℚ) (c : ℕ) where
  grid : 0 < c
  depth : OnGrid c d
  roots : ∀ a : R, OnGrid c (v (D.datum.root a))
  coeff : Y.f.Gridded c
  ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G
  [affine : IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
  apartment : Y.C.InApartment ν w
  dN : Measure (Y.C.radicalLie ν)
  [haar : dN.IsAddHaarMeasure]
  unit : dN {n | n.val ∈ Y.f.lattice v 0} = 1
  change (z : RationalLie.Space Y.M.G) (_ : Y.M.RegularIn R z)
      (l : rationalPoints J.L.G) (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure] :
    let X := Lie.targetMapLinear J.l F (l⁻¹ • J.point z)
    0 < J.radicalMass U 1 du ∧
    ∀ f : RationalLie.Space Y.C.G → ℂ,
      Integrable (fun n : Y.C.radicalLie ν => f (X + n.val)) dN →
      Integrable (fun b => f ((J.unipotent b)⁻¹ • X)) du ∧
      (lieDiscriminantFactor F (Lie.targetMapLinear Y.i F z) : ℂ) / J.radicalMass U 1 du *
          (∫ b, f ((J.unipotent b)⁻¹ • X) ∂du) =
        (lieDiscriminantFactor F (J.point z) : ℂ) *
          ∫ n : Y.C.radicalLie ν, f (X + n.val) ∂dN

attribute [instance] RadicalMeasure.affine RadicalMeasure.haar

variable {J U} {w : D.X →ₗ[ℤ] ℤ} {c : ℕ}

/-- The normalized group integral on each Levi orbit equals the inflation
of the finite radical test multiplied by the Levi discriminant factor. -/
theorem RadicalMeasure.integral_test (M : J.RadicalMeasure U w d c)
    (hr : RadicalIntegralStatement.{i,x,y,r,u}) (hw : ∀ a : T, w (D.datum.root a) = 0)
    (L : J.Slice s v d) [∀ q, Finite (t.grade v q)] [Finite (s.grade v d)]
    (z : RationalLie.Space Y.M.G) (hz : Y.M.RegularIn R z)
    (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure]
    (φ : t.grade v d → ℂ) (a : LeftQuotient (J.centralizer z)) :
    Integrable (fun b => J.test z (Y.f.inflate (U.compact.range_eq d) φ) (J.unipotent b) a) du ∧
    (lieDiscriminantFactor F (Lie.targetMapLinear Y.i F z) : ℂ) / J.radicalMass U 1 du *
        (∫ b, J.test z (Y.f.inflate (U.compact.range_eq d) φ) (J.unipotent b) a ∂du) =
      (lieDiscriminantFactor F (J.point z) : ℂ) *
        descend (J.centralizer z)
          (fun l => L.b.inflate L.range_eq (t.radicalTest s J.sub w v d c φ) (l⁻¹ • J.point z))
          (by
            intro h l
            have hh : h.val⁻¹ • J.point z = J.point z :=
              mem_stabilizer_iff.mp ((J.centralizer z).inv_mem h.property)
            rw [mul_inv_rev, mul_smul, hh]) a := by
  induction a using Quotient.inductionOn with
  | _ l =>
    obtain ⟨hInt, heq⟩ := (hr Y.f L.b J.l J.sub L.coords M.ν w M.apartment hw v d c M.grid
      M.depth M.roots M.coeff.2 t s U.compact.range_eq L.range_eq M.dN M.unit).2.2 φ
        (l⁻¹ • J.point z)
    obtain ⟨hi, hm⟩ := (M.change z hz l du).2 (Y.f.inflate (U.compact.range_eq d) φ) hInt
    refine ⟨hi, hm.trans (congrArg (fun x : ℂ =>
      (lieDiscriminantFactor F (J.point z) : ℂ) * x) (heq.trans ?_))⟩
    change _ = L.b.inflate L.range_eq (t.radicalTest s J.sub w v d c φ) (l⁻¹ • J.point z)
    dsimp only [Chart.Coordinates.inflate, Transport.radicalTest]
    split <;> simp

variable {v' : ToralPoint D ℚ} {Z' : Residual t v'} {D₁ : Y.At Z'}
  {n : rationalPoints Y.C.G} {φ : t.grade v d → ℂ} {ψ : t.grade v' d → ℂ}

theorem radicalMass_moves (J : Y.Parabolic T q) (hn : U.Moves D₁ n φ ψ)
    (du : Measure (rationalPoints J.U)) :
    J.radicalMass U n du = J.radicalMass D₁ 1 du := by
  simp only [radicalMass, inv_one, one_mul, mul_one, hn.group]

theorem test_moves (J : Y.Parabolic T q) (hn : U.Moves D₁ n φ ψ)
    (z : RationalLie.Space Y.M.G) (a : LeftQuotient (J.centralizer z))
    (x : rationalPoints Y.C.G) (y : D₁.compact.K) (hy : y.val * n = n * x)
    (b : rationalPoints J.U) :
    J.test z (Y.f.inflate (U.compact.range_eq d) φ) (J.unipotent b * n * x) a =
    J.test z (Y.f.inflate (D₁.compact.range_eq d)
      (fun p => ψ ((D₁.action d y)⁻¹ p))) (J.unipotent b) a := by
  induction a using Quotient.inductionOn with
  | _ l =>
    let X := (J.unipotent b)⁻¹ • Lie.targetMapLinear J.l F (l⁻¹ • J.point z)
    change Y.f.inflate (U.compact.range_eq d) φ
      ((J.unipotent b * n * x)⁻¹ • Lie.targetMapLinear J.l F (l⁻¹ • J.point z)) =
      Y.f.inflate (D₁.compact.range_eq d) (fun p => ψ ((D₁.action d y)⁻¹ p)) X
    rw [mul_assoc, ← hy, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, ← hn.test]
    have hs : y.val⁻¹ • X ∈ Y.f.lattice v' d ↔ X ∈ Y.f.lattice v' d := by
      constructor
      · intro h
        simpa only [smul_inv_smul] using D₁.compact.stable d y ⟨_, h⟩
      exact fun h => D₁.compact.stable d y⁻¹ ⟨_, h⟩
    change Y.f.inflate (D₁.compact.range_eq d) ψ (y.val⁻¹ • X) = _
    unfold Chart.Coordinates.inflate
    by_cases hx : X ∈ Y.f.lattice v' d
    · simp only [dite_eq_left (hs.mpr hx), dite_eq_left hx, ← map_inv (D₁.action d)]
      exact congrArg ψ (D₁.compact.equivariant d y⁻¹ ⟨X, hx⟩)
    rw [dite_eq_right (mt hs.mp hx), dite_eq_right hx]

end Inherited.Parabolic

/-- Simultaneous choices of positive roots and grid for the normalized
radical change of variables at a rational position. -/
def RadicalMeasureStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Z : Residual t v} (U : Y.At Z) (U' : Y'.At Z)
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q),
    ∃ (w : D.X →ₗ[ℤ] ℤ) (c : ℕ),
      (∀ a : R, w (D.datum.root a) = 0 ↔ a.val ∈ T) ∧
      (∀ a : R, 0 ≤ w (D.datum.root a) ↔ a.val ∈ q) ∧
      Nonempty (J.RadicalMeasure U w d c) ∧ Nonempty (J'.RadicalMeasure U' w d c)

end Langlands.Endoscopy.Weighted.Facet
