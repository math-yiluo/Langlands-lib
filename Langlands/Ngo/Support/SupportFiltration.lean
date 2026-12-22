import Langlands.Ngo.Support.SupportEstimate
import Langlands.Algebra.ExteriorFiltration
import Mathlib.LinearAlgebra.DirectSum.Basis

/-! # Freeness by descending induction on supports -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

/-- The abutment over a geometric point, retaining all ordinary degrees. -/
abbrev stalkTotal (C : Db ℓ X) (x : X) :=
  ⨁ m : ℤ, ((stalk ℓ X x m).obj C : Type (u+1))

/-- The row of ordinary degree `m` in the support summands, summed over
the perverse index. -/
abbrev supportRow (B : ℤ → Heart ℓ X) (x : X) (m : ℤ) :=
  ⨁ n : ℤ, ((stalk ℓ X x m).obj (B n).obj : Type (u+1))

/-- The actual perverse summands with the prescribed support. -/
def SupportPieces [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0)
    (C : Db ℓ X) (Z : Set X) (B : ℤ → Heart ℓ X) : Prop :=
  (∀ n, Nonempty (Retract (B n) ((perverseCohomology ℓ X h n).obj C))) ∧
  (∀ n, (∃ T, IsSupportFactor ℓ T (B n) ∧ closedSupport ℓ T.obj = Z) ↔ ¬ IsZero (B n))

/-- The operator attached to a degree-one homology class lowers the perverse
index of this row by one. -/
def RowLowering (B : ℤ → Heart ℓ X) (x : X) (m : ℤ)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)] : Prop :=
  let D := fun n : ℤ => ((stalk ℓ X x m).obj (B n).obj : Type (u+1))
  ∀ (v : V) (n : ℤ) (a : D n), ∃ b : D (n - 1),
    ExteriorAlgebra.ι (PadicAlgCl ℓ) v • DirectSum.of D n a = DirectSum.of D (n - 1) b

/-- Increasing reindexing `L j = F^(1-j)` of the decreasing filtration in
§7.6. The layer indexed by `j` corresponds to ordinary row `-j`. -/
def SupportLayers (A : Type*) [Ring A] (H M : Type*) [AddCommGroup H] [Module A H]
    [AddCommGroup M] [Module A M] (k : ℤ) (J : Type*) (R : J → ℤ → Type*)
    [∀ t m, AddCommGroup (R t m)] [∀ t m, Module A (R t m)] : Prop :=
  ∃ (L : ℤ → Submodule A H) (l u : ℤ), Monotone L ∧ L l = ⊥ ∧ L u = ⊤ ∧ l ≤ k ∧ k < u ∧
    let Q := fun j : ℤ => (L (j + 1)) ⧸ (L j).comap (L (j + 1)).subtype
    (∀ j, l ≤ j → j < u → j ≠ k → Nonempty (Q j ≃ₗ[A] ⨁ t : J, R t (-j))) ∧
    ∃ (s : M →ₗ[A] Q k) (p : Q k →ₗ[A] M), Function.LeftInverse p s

/-- Transfer from free fibre cohomology to support summands. The comparison
for strictly larger supports is conditional on their own generic freeness. -/
def SupportFiltrationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (d : ℕ)
    (I : Set (Set X)) [Finite I] (x : I → X) (z δ : I → ℕ)
    (B : I → ℤ → Heart ℓ X) (V : I → Type (u+1))
    [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
    [∀ i, Module.Finite (PadicAlgCl ℓ) (V i)],
    let A := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
    let H := fun i => stalkTotal ℓ C (x i)
    let M := fun i => supportRow ℓ (B i) (x i) (-(z i : ℤ))
    let J := fun i : I => {t : I // i < t}
    let R := fun i (t : J i) => supportRow ℓ (B t.val) (x i)
    ∀ [∀ i, Module (A i) (H i)] [∀ i, IsScalarTower (PadicAlgCl ℓ) (A i) (H i)]
      [∀ i, Module.Finite (PadicAlgCl ℓ) (H i)] [∀ i, Module.Free (A i) (H i)]
      [∀ i, Module (A i) (M i)] [∀ i, IsScalarTower (PadicAlgCl ℓ) (A i) (M i)]
      [∀ i, Nontrivial (M i)] [∀ i (t : J i) m, Module (A i) (R i t m)],
      (∀ i, x i ∈ i.val) → (∀ i, SupportPieces ℓ h C i.val (B i)) →
      (∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) →
      (∀ i, RowLowering ℓ (B i) (x i) (-(z i : ℤ)) (V i)) →
      (∀ i, SupportLayers (A i) (H i) (M i) (z i) (J i) (R i)) →
      (∀ i (t : J i), Module.Free (A t.val) (M t.val) → ∀ m, Module.Free (A i) (R i t m)) →
      ∀ i, Module.Free (A i) (M i) ∧ FreeSupportAction ℓ h C i.val (z i) d (δ i)

end Langlands.Ngo.Support
