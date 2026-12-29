import Langlands.Endoscopy.Weighted.FacetFixerSteps
import Langlands.Endoscopy.Weighted.FacetHeckeFormula
import Langlands.Endoscopy.Weighted.FacetModelPieces

/-! # Two comparisons between group and Lie lattice indices -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u

attribute [local instance] fixerTopology

namespace Iwahori

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

/-- The depth-zero root coordinates supported in `s`. -/
def part (t : Transport R k) (z : ToralPoint D ℚ) (s : Set R) : Set (Residues R k) :=
  {x | x ∈ t.grade z 0 ∧ x.1 = 0 ∧ ∀ a, x.2 a ≠ 0 → a ∈ s}

/-- The roots strictly increasing from `z` toward `p`. -/
def toward (z p : ToralPoint D ℚ) (R : Set D.I) : Set R :=
  {a | z (D.datum.root a) < p (D.datum.root a)}

end Iwahori

/-- The product over all walls through `z` counts the part of the depth-zero
grade supported on the roots increasing toward a regular position `p`. -/
def WallProductStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {b : Words W} {t : Transport R k} {N : ℕ}
    {z p : ToralPoint D ℚ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy b → C.Realizes t → t.Position z → t.Regular p →
      (∏ᶠ (H : Set (ToralPoint D ℚ)) (_ : t.IsWall H ∧ z ∈ H), t.wallParam H) =
        (Nat.card (Iwahori.part t z (Iwahori.toward z p R)) : ℝ)

/-- The Lie lattice comparison on a short step counts precisely the root
coordinates increasing in the incoming direction. -/
def LatticeStepStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {p v q : ToralPoint D ℚ} {e : ℕ} {f : C.Coordinates},
    C.Realizes t → f.Gridded e → t.Position v → t.Position q →
    v ∈ openSegment ℚ p q → NoCrossing R e v q →
      (f.lattice q 0).relIndex (f.lattice v 0) =
        Nat.card (Iwahori.part t v (Iwahori.toward v p R))

/-- At a position `v` approached from `p`, impose the additional condition of
fixing `q`. If there are no reversals of strict grid comparisons between `v`
and `q`, the cost is at most the index of the depth-zero lattice intersection
in the lattice at `v`. -/
def FixerStepBoundStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {b : Words W} {t : Transport R k} {N e : ℕ}
    {p v q : ToralPoint D ℚ} {f : C.Coordinates},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy b → C.Realizes t → 0 < e → f.Gridded e →
    t.Position p → t.Position v → t.Position q → v ∈ openSegment ℚ p q →
    NoCrossing R e v q →
      (C.fixer q).relIndex (C.fixer v ⊓ C.fixer p) ≤
        (f.lattice q 0).relIndex (f.lattice v 0)

/-- Translating by an invariant integral cocharacter gives a lower bound
on the index for every compact open subgroup. The displacement only has to
agree with the cocharacter on roots. -/
def CocharacterIndexBoundStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {b : Words W} {t : Transport R k} {N : ℕ}
    {p q : ToralPoint D ℚ} {w : D.X →ₗ[ℤ] ℤ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy b → C.Realizes t → t.Position p → t.Position q →
    (∀ τ χ, w (t.weight τ χ) = w χ) →
    (∀ a : R, (w (D.datum.root a) : ℚ) = (q - p) (D.datum.root a)) →
    ∀ (f : C.Coordinates) (J : Subgroup (rationalPoints C.G)),
      IsOpen (J : Set (rationalPoints C.G)) → IsCompact (J : Set (rationalPoints C.G)) →
      ∃ g : rationalPoints C.G,
        (∀ v : ToralPoint D ℚ, (C.fixer v).map (MulAut.conj g).toMonoidHom =
          C.fixer (v + (q - p))) ∧
        (f.lattice q 0).relIndex (f.lattice p 0) ≤
          (J.map (MulAut.conj g).toMonoidHom).relIndex J

/-- Directed comparison for any two alcoves of the chart. -/
def AlcoveIndexStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {b : Words W} {N : ℕ}
    {p q : ToralPoint D ℚ},
    C.Realizes t → WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy b → ∀ f : C.Coordinates, t.Regular p → t.Regular q →
      (C.alcoveFixer t q).relIndex (C.alcoveFixer t p) =
        (f.lattice q 0).relIndex (f.lattice p 0)

end Langlands.Endoscopy.Weighted.Facet
