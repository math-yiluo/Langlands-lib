import Langlands.Endoscopy.Weighted.FacetGeometricFixer

/-! # Reduction of the full fixer through the `θ`-fixed geometric points of a geometric grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace GeometricGrading

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}

/-- The geometric points of the split group fixed by `θ` and by the twisted
Frobenius `φ ∘ Frob`. -/
def FixedPoints (Γ : GeometricGrading t v w) : Set (GeometricLie.Points (AlgebraicClosure k) Γ.S.G) :=
  {z | Γ.S.autPoints Γ.θ z = z ∧ Γ.twistPoints (arithmeticFrobenius k • z) = z}

/-- A geometric point of the base-changed split group is fixed by `θ` exactly
when it comes from the full fixed group `C`. -/
theorem comp_θ_eq_iff (Γ : GeometricGrading t v w)
    (z : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj Γ.S.G)
      (AlgebraicClosure k)) :
    z ≫ Γ.θ.asIso.hom.hom.hom = z ↔
      ∃ c : Lie.AffinePoints Γ.C (AlgebraicClosure k), c ≫ Γ.j.hom.hom = z := by
  have h := Γ.fixed.2
  rw [FiniteOrderAction.rootsAction_fixedSubgroup] at h
  change z ∈ (endomorphismFixedSubgroup Γ.θ.asIso.hom).carrier _ ↔ _
  rw [← h]
  exact MonoidHom.mem_range

/-- A geometric point of the split group is fixed by `θ` exactly when it is
the image of a geometric point of the full fixed group `C`. -/
theorem autPoints_θ_eq_iff (Γ : GeometricGrading t v w)
    (z : GeometricLie.Points (AlgebraicClosure k) Γ.S.G) :
    Γ.S.autPoints Γ.θ z = z ↔ ∃ c : Lie.AffinePoints Γ.C (AlgebraicClosure k), Γ.fixedPoint c = z := by
  have e : Γ.S.autPoints Γ.θ z = z ↔
      (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).symm z ≫
        Γ.θ.asIso.hom.hom.hom =
      (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).symm z := by
    unfold SplitChart.autPoints
    rw [← (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).symm.injective.eq_iff,
      MulEquiv.symm_apply_apply]
  rw [e, comp_θ_eq_iff]
  refine exists_congr fun c => ?_
  rw [fixedPoint_apply, ← (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G
    (AlgebraicClosure k)).symm.injective.eq_iff, MulEquiv.symm_apply_apply]

/-- Geometric points of the full fixed group are determined by their images
in the split group. -/
theorem fixedPoint_injective (Γ : GeometricGrading t v w) : Function.Injective Γ.fixedPoint := by
  intro c c' h
  rw [fixedPoint_apply, fixedPoint_apply] at h
  have h' := (Lie.affineBaseChangeEquiv k (AlgebraicClosure k) Γ.S.G (AlgebraicClosure k)).injective h
  apply (Γ.fixed.pointsEquiv _).injective
  apply Subtype.ext
  rw [SubgroupFunctor.IsRepresentedBy.pointsEquiv_apply_coe,
    SubgroupFunctor.IsRepresentedBy.pointsEquiv_apply_coe]
  exact h'

/-- The image of a geometric point of the full fixed group is fixed by `θ`. -/
theorem autPoints_fixedPoint (Γ : GeometricGrading t v w) (c : Lie.AffinePoints Γ.C (AlgebraicClosure k)) :
    Γ.S.autPoints Γ.θ (Γ.fixedPoint c) = Γ.fixedPoint c :=
  (autPoints_θ_eq_iff Γ _).mpr ⟨c, rfl⟩

/-- A geometric point of the full fixed group has its image among the `θ`-fixed
and twisted-Frobenius-fixed points exactly when it is fixed by the twisted
Frobenius. -/
theorem fixedPoint_mem_fixedPoints_iff (Γ : GeometricGrading t v w)
    (c : Lie.AffinePoints Γ.C (AlgebraicClosure k)) :
    Γ.fixedPoint c ∈ Γ.FixedPoints ↔ Γ.TwistFixed c :=
  ⟨fun h => h.2, fun h => ⟨autPoints_fixedPoint Γ c, h⟩⟩

end GeometricGrading

local instance pointFixerTopology {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    (C : Chart R P) : TopologicalSpace (rationalPoints C.G) :=
  rationalPointTopology F C.G.X

/-- A reduction of the full fixer onto the `θ`-fixed and twisted-Frobenius-fixed
geometric points of a geometric grading: a homomorphism to the geometric points
of the split group with exactly these points as image and with open kernel,
under which the leading terms of lattice vectors in the common grade transform,
after expansion in the split coordinates, through the adjoint action. -/
structure Chart.Coordinates.PointReduction {D : BasedDatum.{i,x,y}} {W R : Set D.I}
    {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}
    {C : Chart R P} (f : C.Coordinates) (Γ : GeometricGrading t v w) where
  /-- The reduction homomorphism. -/
  red : C.fixer v →* GeometricLie.Points (AlgebraicClosure k) Γ.S.G
  /-- Its image is the set of `θ`-fixed and twisted-Frobenius-fixed points. -/
  range : Set.range red = Γ.FixedPoints
  /-- Its kernel is open in the rational points. -/
  kerOpen : IsOpen (red.ker.map (C.fixer v).subtype : Set (rationalPoints C.G))
  /-- Leading terms in the common grades transform through the adjoint action. -/
  equivariant (d : ℚ) (g : C.fixer v) (X Y : f.lattice v d) : Y.val = g.val • X.val →
    f.leading v d X ∈ t.grade v d → f.leading v d Y ∈ t.grade v d →
      Γ.S.expand (f.leading v d Y) =
        adjoint Γ.S.G (AlgebraicClosure k) (red g) (Γ.S.expand (f.leading v d X))

/-- **Reduction through the fixed points of `θ`.** At positions with tame root
values, for a chart normalized by the words and realizing the transport, and
for every standard geometric grading for these words, the full fixer reduces
onto the geometric points of the split group fixed by `θ` and by the twisted
Frobenius `φ ∘ Frob`. -/
def GeometricPointReductionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) (Γ : GeometricGrading t v w), Γ.Standard →
      Nonempty (f.PointReduction Γ)

/-- The reduction through the fixed points of `θ` gives the reduction through
the full fixed group. -/
theorem geometricFixerReduction_of_point (h : GeometricPointReductionStatement.{i,x,y,r,u}) :
    GeometricFixerReductionStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hCw htC hv ht f Γ hΓ
  obtain ⟨π⟩ := h hp hr hCw htC hv ht f Γ hΓ
  have hθ : ∀ g, ∃ c, Γ.fixedPoint c = π.red g := fun g =>
    (Γ.autPoints_θ_eq_iff _).mp (π.range ▸ Set.mem_range_self g : π.red g ∈ Γ.FixedPoints).1
  let ρ : C.fixer v →* Lie.AffinePoints Γ.C (AlgebraicClosure k) :=
    { toFun := fun g => (hθ g).choose
      map_one' := Γ.fixedPoint_injective (by rw [(hθ 1).choose_spec, map_one, map_one])
      map_mul' := fun g g' => Γ.fixedPoint_injective (by
        rw [(hθ _).choose_spec, map_mul, map_mul, (hθ g).choose_spec, (hθ g').choose_spec]) }
  have hρ : ∀ g, Γ.fixedPoint (ρ g) = π.red g := fun g => (hθ g).choose_spec
  have hker : ρ.ker = π.red.ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hρ g]
    constructor
    · intro e
      rw [e, map_one]
    · intro e
      exact Γ.fixedPoint_injective (by rw [e, map_one])
  refine ⟨ρ, fun c => ?_, ?_, fun d g X Y e hX hY => ?_⟩
  · rw [MonoidHom.mem_range, ← Γ.fixedPoint_mem_fixedPoints_iff, ← π.range]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (hρ g).symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, Γ.fixedPoint_injective ((hρ g).trans hg)⟩
  · rw [hker]
    exact π.kerOpen
  · rw [hρ]
    exact π.equivariant d g X Y e hX hY

end Langlands.Endoscopy.Weighted.Facet
