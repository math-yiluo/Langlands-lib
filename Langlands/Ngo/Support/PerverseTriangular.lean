import Langlands.Ngo.Support.TriangularRows
import Langlands.Geometry.Perverse.PerverseSplittingProof
import Langlands.Geometry.Perverse.GeometricDetectionProof

/-! # Degree minus one maps in a local perverse splitting -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- The column of perverse index `n` in ordinary degree `-i`. -/
abbrev rowCell (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (B : ℤ → Heart ℓ X) (x : X)
    (i n : ℤ) := ((stalk ℓ X x (-i)).obj (B n).obj : Type (u+1))

/-- In the given vector space splitting, one generator acts by the stalks
of a degree minus one map on a local base. Its perverse indices can differ
from the original ones by a common shift `c`. -/
def LocalCapMatrix (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (C : Db ℓ X)
    (B : ℤ → Heart ℓ X) (x : X) (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ i : ℤ, supportRow ℓ B x (-i)) : Prop :=
  let D := fun i : ℤ => supportRow ℓ B x (-i)
  ∀ v : V, ∃ (Y : Scheme.{u}) (_ : TopologicalSpace.NoetherianSpace Y) (y : Y)
    (c : ℤ) (P : ℤ → Heart ℓ Y) (L : Db ℓ Y)
    (a : ∀ n, (P n).obj⟦-(n + c)⟧ ⟶ L) (b : ∀ t, L ⟶ (P t).obj⟦-(t + c)⟧)
    (f : L ⟶ L⟦(-1 : ℤ)⟧),
    ∀ i n j t : ℤ, t - j = n - i - 1 →
      let F := stalk ℓ Y y (n - i)
      ∃ (α : rowCell ℓ B x i n ≃ₗ[PadicAlgCl ℓ] F.obj ((P n).obj⟦-(n + c)⟧))
        (β : (F.obj ((P t).obj⟦-(t + c)⟧⟦(-1 : ℤ)⟧) : Type (u+1)) ≃ₗ[PadicAlgCl ℓ]
          rowCell ℓ B x j t),
        ∀ z : rowCell ℓ B x i n,
          e (ExteriorAlgebra.ι (PadicAlgCl ℓ) v •
            e.symm (DirectSum.of D i (DirectSum.of (rowCell ℓ B x i) n z))) j =
            DirectSum.of (rowCell ℓ B x j) t
              (β ((F.map (a n ≫ f ≫ (shiftFunctor _ (-1 : ℤ)).map (b t))) (α z)))

/-- A local matrix realization and agreement on the diagonal imply
triangularity and lowering of the perverse index in every row. -/
def PerverseTriangularStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (C : Db ℓ X)
    (B : ℤ → Heart ℓ X) (x : X) (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V],
    let A := ExteriorAlgebra (PadicAlgCl ℓ) V
    let D := fun i : ℤ => supportRow ℓ B x (-i)
    ∀ [Module A (stalkTotal ℓ C x)] [∀ i, Module A (D i)]
      (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ i : ℤ, D i),
      LocalCapMatrix ℓ C B x V e →
      (∀ (v : V) (i n : ℤ) (z : rowCell ℓ B x i n),
        let w := DirectSum.of (rowCell ℓ B x i) n z
        e (ExteriorAlgebra.ι (PadicAlgCl ℓ) v • e.symm (DirectSum.of D i w)) i =
          ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) →
      TriangularGenerators V e ∧ ∀ i : ℤ, RowLowering ℓ B x (-i) V

end Langlands.Ngo.Support
