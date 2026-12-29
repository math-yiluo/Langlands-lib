import Langlands.Endoscopy.Weighted.FacetGradeKernelVolumeInputs

/-! # Two Lie algebra inputs for comparing nearby grade kernels -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u

/-- Distinct integer weights on the Lie algebra, including the toral weight
zero, stay distinct modulo `p`. -/
def SeparatesWeights {D : BasedDatum} (R : Set D.I) (p : ℕ) (c : D.X →ₗ[ℤ] ℤ) : Prop :=
  ∀ m ∈ insert 0 (Set.range fun a : R => c (D.datum.root a)),
    ∀ n ∈ insert 0 (Set.range fun a : R => c (D.datum.root a)),
      m ≠ n → ¬ p ∣ (m - n).natAbs

/-- If positions differ on the roots, one invariant integral direction separates
its weights in the residue field, vanishes on the roots where the positions
agree, and moves at least one root. -/
def SeparatingDirectionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {z z' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position z → t.Position z' →
    (∃ a : R, z (D.datum.root a) ≠ z' (D.datum.root a)) →
    ∃ c : D.X →ₗ[ℤ] ℤ, (∀ τ χ, c (t.weight τ χ) = c χ) ∧
      SeparatesWeights R (ringChar k) c ∧
      (∀ a : R, z (D.datum.root a) = z' (D.datum.root a) → c (D.datum.root a) = 0) ∧
      ∃ a : R, c (D.datum.root a) ≠ 0

/-- The strict depth-zero lattice acts by brackets raising every rational depth
strictly. -/
def StrictLatticeBracketStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {z : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position z →
    ∀ (f : C.Coordinates) (d : ℚ) (Y X : RationalLie.Space C.G),
      Y ∈ f.strict z 0 → X ∈ f.lattice z d → ⁅Y, X⁆ ∈ f.strict z d

end Langlands.Endoscopy.Weighted.Facet
