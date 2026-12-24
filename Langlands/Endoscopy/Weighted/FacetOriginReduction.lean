import Langlands.Endoscopy.Weighted.FacetOriginModel

/-! # The reduction of the full fixer through an integral model at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme
open LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- **Existence of integral models at the origin.** In good characteristic, a
chart normalized by the words has an integral model at the origin reducing onto
every split chart normalized by the same words. -/
def OriginModelExistenceStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → ∀ S : SplitChart R k, S.NormalizedBy w → Nonempty (C.OriginModel S)

/-- **Existence of shifting torus points.** In good characteristic, when the
values of `v` on the roots have denominators prime to the characteristic, some
torus point of the chart takes on every root `a` the chosen power of the
uniformizer of valuation `v a`. -/
def ShiftExistenceStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∃ h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F), C.Shift v h

/-- **The full fixer is integral at the shifted point.** Every point of the
full fixer of `v` becomes integral for an integral model at the origin after
conjugation by a torus point shifting the origin to `v`. -/
def OriginFixerIntegralStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S) {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)},
    C.Shift v h → C.fixer v ≤ M.integral h

/-- **Reductions are fixed by `θ`.** For a standard geometric grading, the
reduction of every point of the full fixer is fixed by `θ`. -/
def OriginInertiaFixedStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (Γ : GeometricGrading t v w), Γ.Standard →
    ∀ (M : C.OriginModel Γ.S) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F))
      (hle : C.fixer v ≤ M.integral h), C.Shift v h →
    ∀ g : C.fixer v, Γ.S.autPoints Γ.θ (M.fixerReduction h hle g) = M.fixerReduction h hle g

/-- **Reductions are fixed by the twisted Frobenius.** For a standard geometric
grading, the reduction of every point of the full fixer is fixed by the
twisted Frobenius `φ ∘ Frob`. -/
def OriginFrobeniusFixedStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (Γ : GeometricGrading t v w), Γ.Standard →
    ∀ (M : C.OriginModel Γ.S) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F))
      (hle : C.fixer v ≤ M.integral h), C.Shift v h →
    ∀ g : C.fixer v,
      Γ.twistPoints (arithmeticFrobenius k • M.fixerReduction h hle g) = M.fixerReduction h hle g

/-- **Leading terms transform through the reduction.** If a point of the full
fixer carries one lattice vector to another and both leading terms lie in the
common grade, the split coordinates of the leading terms are related by the
adjoint action of the reduction of the point. -/
def OriginEquivariantStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S) {t : Transport R k}
    {v : ToralPoint D ℚ} {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
    (hle : C.fixer v ≤ M.integral h), C.Shift v h →
    ∀ (f : C.Coordinates) (d : ℚ) (g : C.fixer v) (X Y : f.lattice v d),
      Y.val = g.val • X.val → f.leading v d X ∈ t.grade v d → f.leading v d Y ∈ t.grade v d →
        S.expand (f.leading v d Y) =
          adjoint S.G (AlgebraicClosure k) (M.fixerReduction h hle g) (S.expand (f.leading v d X))

local instance originFixerTopology {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    (C : Chart R P) : TopologicalSpace (rationalPoints C.G) :=
  rationalPointTopology F C.G.X

/-- **The kernel of the reduction is open.** The points of the full fixer with
trivial reduction form an open subset of the rational points. -/
def OriginKernelOpenStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} (M : C.OriginModel S) {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
    (hle : C.fixer v ≤ M.integral h), C.Shift v h →
    IsOpen ((M.fixerReduction h hle).ker.map (C.fixer v).subtype : Set (rationalPoints C.G))

/-- **The reduction reaches every fixed point.** For a standard geometric
grading, every geometric point of the split group fixed by `θ` and by the
twisted Frobenius is the reduction of a point of the full fixer. -/
def OriginSurjectiveStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (Γ : GeometricGrading t v w), Γ.Standard →
    ∀ (M : C.OriginModel Γ.S) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F))
      (hle : C.fixer v ≤ M.integral h), C.Shift v h →
    ∀ z ∈ Γ.FixedPoints, ∃ g : C.fixer v, M.fixerReduction h hle g = z

/-- The properties of integral models at the origin give the reduction of the
full fixer through the fixed points of `θ`. -/
theorem geometricPointReduction_of_origin
    (hM : OriginModelExistenceStatement.{i,x,y,r,u}) (hs : ShiftExistenceStatement.{i,x,y,r,u})
    (h1 : OriginFixerIntegralStatement.{i,x,y,r,u})
    (h2 : OriginInertiaFixedStatement.{i,x,y,r,u})
    (h3 : OriginFrobeniusFixedStatement.{i,x,y,r,u})
    (h4 : OriginEquivariantStatement.{i,x,y,r,u})
    (h5 : OriginKernelOpenStatement.{i,x,y,r,u})
    (h6 : OriginSurjectiveStatement.{i,x,y,r,u}) :
    GeometricPointReductionStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hCw htC hv ht f Γ hΓ
  obtain ⟨M⟩ : Nonempty (C.OriginModel Γ.S) := hM hp hr hCw Γ.S Γ.norm
  obtain ⟨h, hh⟩ : ∃ h, C.Shift v h := hs hp hr ht
  have hle : C.fixer v ≤ M.integral h := h1 M hh
  refine ⟨⟨M.fixerReduction h hle, ?_, h5 M hle hh,
    fun d g X Y e hX hY => h4 M hle hh f d g X Y e hX hY⟩⟩
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨h2 hp hr hCw htC hv ht Γ hΓ M h hle hh g, h3 hp hr hCw htC hv ht Γ hΓ M h hle hh g⟩
  · intro hz
    exact h6 hp hr hCw htC hv ht Γ hΓ M h hle hh z hz

end Langlands.Endoscopy.Weighted.Facet
