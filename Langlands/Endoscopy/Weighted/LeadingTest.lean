import Langlands.Endoscopy.Weighted.FacetCompact

/-! # Affine pullback on the grade of a leading centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped Classical CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {s : Transport S k} {v w : ToralPoint D ℚ} {d : ℚ}

/-- Pull back a grade test by translation in the centralizer followed by the
map induced by the position. All parameters here lie on the common side. -/
def leadingTest (τ : s.grade w d →+ t.grade v d) (Z : s.grade w d)
    (φ : t.grade v d → ℂ) : s.grade w d → ℂ := fun a => φ (τ (Z + a))

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {E : Chart S P}

/-- The inverse image of the ambient lattice under `Ad(n⁻¹) ∘ dj` is the
smaller lattice, and the induced map on reductions is `τ`. -/
structure GradeEmbedding (f : C.Coordinates) (b : E.Coordinates) (j : E.G ⟶ C.G)
    (n : rationalPoints C.G) (τ : s.grade w d →+ t.grade v d) : Prop where
  lattice (X : RationalLie.Space E.G) :
    n⁻¹ • Lie.targetMapLinear j F X ∈ f.lattice v d ↔ X ∈ b.lattice w d
  leading (X : b.lattice w d) (a : s.grade w d) : b.leading w d X = a.val →
    f.leading v d ⟨n⁻¹ • Lie.targetMapLinear j F X.val, (lattice X.val).mpr X.property⟩ = (τ a).val

/-- The invariant orbit test at `j(h) n k` is the inflation of a single
translated grade test evaluated at `Ad(h⁻¹)b₀`. -/
def LeadingTestStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {t : Transport R k} {s : Transport S k} {v w : ToralPoint D ℚ} {d : ℚ}
    (M : Residual t v) (τ : s.grade w d →+ t.grade v d) (Z : s.grade w d)
    (φ : t.grade v d → ℂ), (∀ g : M.H, ∀ a, φ (g • a) = φ a) →
    ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P} {E : Chart S P}
      (f : C.Coordinates) (b : E.Coordinates) (U : Compact f M)
      (hb : (b.leading w d).range = s.grade w d) (j : E.G ⟶ C.G) (n : rationalPoints C.G),
      GradeEmbedding f b j n τ →
    ∀ (z : b.lattice w d), b.leading w d z = Z.val →
      (∀ g : rationalPoints E.G, g • z.val = z.val) →
    ∀ (b₀ : RationalLie.Space E.G) (h : rationalPoints E.G) (k₀ : rationalPoints C.G), k₀ ∈ U.K →
      let X := (rationalPoints.map j h * n * k₀)⁻¹ • Lie.targetMapLinear j F (z.val + b₀)
      let Y := h⁻¹ • b₀
      (X ∈ f.lattice v d ↔ Y ∈ b.lattice w d) ∧
      (if hx : X ∈ f.lattice v d then φ (f.reduce v d t (U.range_eq d).le ⟨X, hx⟩) else 0) =
      (if hy : Y ∈ b.lattice w d then leadingTest τ Z φ (b.reduce w d s hb.le ⟨Y, hy⟩) else 0)

end Langlands.Endoscopy.Weighted.Facet
