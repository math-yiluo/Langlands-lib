import Langlands.Endoscopy.Weighted.FacetHeightLaw

/-! # Paired parabolic double cosets in a chart apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v w' : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
  {Z' : Residual t w'} {τ : ∀ d, t.grade v d ≃+ t.grade w' d}

namespace Inherited.At

variable (U : Y.At Z) (D' : Y.At Z') {n : rationalPoints Y.C.G}

/-- Conjugate the full fixer using the motion on the enlarged apartment. -/
theorem mem_conjugate (h : Y.C.Carries v w' n) (g : rationalPoints Y.C.G) :
    g ∈ D'.compact.K ↔ n⁻¹ * g * n ∈ U.compact.K := by
  rw [D'.full, U.full, ← Chart.carries_self_iff, ← Chart.carries_self_iff]
  constructor
  · intro hg
    rw [mul_assoc]
    exact (h.trans hg).trans h.symm
  · intro hg
    simpa [mul_assoc] using (h.symm.trans hg).trans h

theorem reduce_motion (h : Chart.GradedMotion Y.f v w' n τ) (d : ℚ) (X : Y.f.lattice v d) :
    Y.f.reduce w' d t (D'.compact.range_eq d).le
      ⟨n • X.val, (h.lattice d _).mpr X.property⟩ =
      τ d (Y.f.reduce v d t (U.compact.range_eq d).le X) :=
  Subtype.ext (h.leading d X _ rfl)

theorem moves_of_graded (hn : n ∈ Y.base.model.integralPoints)
    (h : Chart.GradedMotion Y.f v w' n τ) (d : ℚ) (φ : t.grade v d → ℂ) :
    U.Moves D' n φ (φ ∘ (τ d).symm) := by
  refine ⟨hn, U.mem_conjugate D' h.carries, fun X => ?_⟩
  obtain ⟨X, rfl⟩ := MulAction.surjective n X
  rw [inv_smul_smul]
  by_cases hx : X ∈ Y.f.lattice v d
  · rw [Chart.Coordinates.inflate, dite_eq_left ((h.lattice d X).mpr hx),
      Function.comp_apply, U.reduce_motion D' h d ⟨X, hx⟩, AddEquiv.symm_apply_apply,
      Chart.Coordinates.inflate, dite_eq_left hx]
  · simp only [Chart.Coordinates.inflate, h.lattice d X, hx, ↓reduceDIte]

/-- The old permutation and the conjugated permutation intertwine
through the common grade isomorphism. -/
theorem action_motion (h : Chart.GradedMotion Y.f v w' n τ)
    (g : U.compact.K) (g' : D'.compact.K) (he : g'.val * n = n * g.val)
    (d : ℚ) (a : t.grade v d) :
    D'.action d g' (τ d a) = τ d (U.action d g a) := by
  obtain ⟨X, rfl⟩ := Y.f.reduce_surjective v d t (U.compact.range_eq d) a
  rw [← U.reduce_motion D' h d X]
  change D'.compact.red g' • _ = τ d (U.compact.red g • _)
  rw [← D'.compact.equivariant d g', ← U.compact.equivariant d g,
    ← U.reduce_motion D' h]
  congr 1
  apply Subtype.ext
  change g'.val • n • X.val = n • g.val • X.val
  rw [← mul_smul, he, mul_smul]

end Inherited.At

/-- The common part of one representative in the two fields. The
ambient motion and the enclosing motion have the same target. -/
structure CellMotion (t : Transport R k) (t₀ : Transport R₀ k)
    (v : ToralPoint D ℚ) where
  target : ToralPoint D ℚ
  position : t.Position target
  outerPosition : t₀.Position target
  admissible : ∀ d, t.Admissible v d → t.Admissible target d
  move : ∀ d, t.grade v d ≃+ t.grade target d
  outerMove : ∀ d, t₀.grade v d ≃+ t₀.grade target d
  residual : Residual t target
  outerResidual : Residual t₀ target

namespace Inherited

variable {U : Y.At Z} (i : U.Inclusion U₀)

/-- A local realization of a motion on both grades. -/
structure Representative (i : U.Inclusion U₀) (a : CellMotion t t₀ v) where
  n : rationalPoints Y.C.G
  integral : n ∈ Y.base.model.integralPoints
  graded : Chart.GradedMotion Y.f v a.target n a.move
  outerGraded : Chart.GradedMotion Y₀.f v a.target (rationalPoints.map i.j n) a.outerMove
  moved : Y.At a.residual
  outerMoved : Y₀.At a.outerResidual
  inclusion : moved.Inclusion outerMoved
  same : inclusion.j = i.j

theorem Representative.outer_action {a : CellMotion t t₀ v} (r : Representative i a)
    (g : U.compact.K) (g' : r.moved.compact.K) (he : g'.val * r.n = r.n * g.val)
    (d : ℚ) (z : t₀.grade v d) :
    r.inclusion.action d g' (a.outerMove d z) = a.outerMove d (i.action d g z) := by
  apply U₀.action_motion r.outerMoved r.outerGraded (i.map g) (r.inclusion.map g')
  change rationalPoints.map r.inclusion.j g'.val * rationalPoints.map i.j r.n =
    rationalPoints.map i.j r.n * rationalPoints.map i.j g.val
  rw [r.same, ← map_mul, he, map_mul]

namespace Parabolic

variable (J : Y.Parabolic T q)

/-- Compatibility of a compact with the Levi projection. -/
def Projects (D' : Y.At Z') : Prop :=
  ∀ l b, rationalPoints.map J.l l * J.unipotent b ∈ D'.compact.K →
    rationalPoints.map J.l l ∈ D'.compact.K

/-- Membership in the parabolic cell with the original compact. -/
def cell (U : Y.At Z) (n : rationalPoints Y.C.G) : Set (rationalPoints Y.C.G) :=
  {g | ∃ l b, n⁻¹ * ((rationalPoints.map J.l l * J.unipotent b)⁻¹ * g) ∈ U.compact.K}

theorem mem_cell {a : CellMotion t t₀ v} (r : Representative i a) (g : rationalPoints Y.C.G) :
    g ∈ J.cell U r.n ↔
      ∃ l b, (rationalPoints.map J.l l * J.unipotent b)⁻¹ * (g * r.n⁻¹) ∈ r.moved.compact.K := by
  simp only [cell, Set.mem_ofPred_eq, U.mem_conjugate r.moved r.graded.carries, mul_assoc,
    inv_mul_cancel, mul_one]

def Cells {b : ℕ} {a : Fin b → CellMotion t t₀ v}
    (r : ∀ j, Representative i (a j)) : Prop :=
  (∀ g, ∃! j, g ∈ J.cell U (r j).n) ∧ ∀ j, J.Projects (r j).moved

end Parabolic
end Inherited

/-- Paired form of the cell decomposition used in Waldspurger C §5.3. -/
def DoubleCosetsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀'),
    J.Projects U ∧ J'.Projects U' ∧
    ∃ (b : ℕ) (a : Fin b → CellMotion t t₀ v)
      (r : ∀ j, Inherited.Representative i (a j)) (r' : ∀ j, Inherited.Representative i' (a j)),
    J.Cells i r ∧ J'.Cells i' r'

end Langlands.Endoscopy.Weighted.Facet
