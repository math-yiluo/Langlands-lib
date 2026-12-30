import Langlands.Endoscopy.Weighted.FacetHeckeFormula

/-! # A simple reflection shortening the distance to a regular position -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w

/-- Given a regular target outside the base alcove, a simple reflection takes
the target one wall closer to the base alcove. -/
def AlcoveStepStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ c p : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Regular c → t.InClosure v₀ c →
    ∀ (_ : Inherited t S W v₀ e P), t.Regular p →
      0 < Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c p} →
      ∃ s : t.iwahoriWeyl v₀, t.IsReflection c s ∧
        Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c p} =
        Nat.card {J : Set (ToralPoint D ℚ) // t.IsWall J ∧ Separates J c (s.val p)} + 1

end Langlands.Endoscopy.Weighted.Facet
