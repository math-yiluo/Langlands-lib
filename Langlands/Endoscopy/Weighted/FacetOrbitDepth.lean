import Langlands.Endoscopy.Weighted.FacetFixer
import Langlands.Endoscopy.Weighted.FacetNormalization
import Langlands.Endoscopy.Weighted.FacetGrading

/-! # Toral orbits and support of grade tests -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- On the geometric orbit of a toral element, membership in a split
    filtration lattice forces the same bound on every toral coordinate. -/
def OrbitDepthStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {C : Chart R P} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → C.NormalizedBy w →
    ∀ (v : ToralPoint D ℚ) (d : ℚ) (X : ToralPoint D (SeparableClosure F))
      (g : GeometricLie.Points (SeparableClosure F) C.G),
      C.splitBound v d (adjoint C.G (SeparableClosure F) g (C.expand (X, 0))) →
      ∀ χ, ((d : ℝ) : WithTop ℝ) ≤
        LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X χ)

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {w : Words W} {N : ℕ}
  {f : C.Coordinates} {t : Transport R k} {v : ToralPoint D ℚ} {d : ℚ}
  {X : ToralPoint D B.tameField} {y : RationalLie.Space C.G}

local notation "K" => SeparableClosure F

/-- Rational vectors geometrically conjugate to the indicated toral vector. -/
def Chart.OnOrbit (C : Chart R P) (X : ToralPoint D B.tameField)
    (y : RationalLie.Space C.G) : Prop :=
  ∃ g : GeometricLie.Points K C.G,
    adjoint C.G K g (C.expand (B.geometricPoint X, 0)) = (GeometricLie.extend K C.G y).val

namespace Chart.OnOrbit

theorem bound (h : C.OnOrbit X y) (hdepth : OrbitDepthStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy w) (hy : y ∈ f.lattice v d) (χ : D.X) :
    (d : WithTop ℚ) ≤ P.graded.val (X χ) := by
  obtain ⟨g, hg⟩ := h
  have hb := (f.splitBound_iff v d y).mpr hy
  rw [← hg] at hb
  apply ratToRealTop_le_iff.mp
  unfold ratToRealTop
  rw [P.val_eq]
  exact hdepth hp hr hw v d (B.geometricPoint X) g hb χ

/-- A test inflated by zero vanishes on an orbit of strictly smaller depth. -/
theorem test_zero (h : C.OnOrbit X y) (hdepth : OrbitDepthStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy w) (hlt : ∃ χ, P.graded.val (X χ) < (d : WithTop ℚ))
    (hd : (f.leading v d).range ≤ t.grade v d) (φ : t.grade v d → ℂ) :
    (if hy : y ∈ f.lattice v d then φ (f.reduce v d t hd ⟨y, hy⟩) else 0) = 0 := by
  obtain ⟨χ, hχ⟩ := hlt
  exact dite_eq_right (fun hy => hχ.not_ge (h.bound hdepth hp hr hw hy χ))

end Chart.OnOrbit

namespace Compact

variable {M : Residual t v} (U : Compact f M) (L : M.Grading)

/-- At a cut strictly below all toral valuations, every rational lattice
    point of the geometric orbit reduces to a nilpotent element. -/
def NilpotentSupport : Prop :=
  ∀ (d : ℚ) (X : ToralPoint D B.tameField), (∀ χ, (d : WithTop ℚ) < P.graded.val (X χ)) →
    ∀ y : f.lattice v d, C.OnOrbit X y.val →
      L.Nilpotent d (f.reduce v d t (U.range_eq d).le y)

/-- Tests vanishing on the nilpotent cone give zero on all these orbits. -/
theorem NilpotentSupport.test_zero (hs : U.NilpotentSupport L) (h : C.OnOrbit X y)
    (hlt : ∀ χ, (d : WithTop ℚ) < P.graded.val (X χ))
    (φ : t.grade v d → ℂ) (hφ : ∀ z, L.Nilpotent d z → φ z = 0) :
    (if hy : y ∈ f.lattice v d then φ (f.reduce v d t (U.range_eq d).le ⟨y, hy⟩) else 0) = 0 := by
  split
  · exact hφ _ (hs d X hlt _ h)
  · rfl

end Compact
end Langlands.Endoscopy.Weighted.Facet
