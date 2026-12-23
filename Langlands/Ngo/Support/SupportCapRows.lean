import Langlands.Ngo.Support.CapRows
import Langlands.Ngo.Support.SupportRowLayers

/-! # The cap filtration from local orthogonality by support -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- A local lift for each generator, with vanishing of ordinary Hom between
pieces of different support after pullback in successive perverse degrees. -/
def SupportCapLift (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} {I : Type v}
    (C : Db ℓ X) (P : ℤ → Heart ℓ X) (B : I → ℤ → Heart ℓ X) (x : X)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)] : Prop :=
  ∀ v : V, ∃ (Y : Scheme.{u}) (_ : TopologicalSpace.NoetherianSpace Y)
    (g : Y ⟶ X) (y : Y) (_ : g y = x)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (c : ℤ) (f : (pull ℓ g).obj C ⟶ ((pull ℓ g).obj C) ⟦(-1 : ℤ)⟧),
    (∀ n, le ℓ Y c ((pull ℓ g).obj (P n).obj) ∧ ge ℓ Y c ((pull ℓ g).obj (P n).obj)) ∧
    (∀ (m : ℤ) (z : stalkSpace ℓ C x m),
      ExteriorAlgebra.ι (PadicAlgCl ℓ) v • DirectSum.of (stalkSpace ℓ C x) m z =
        DirectSum.of (stalkSpace ℓ C x) (m - 1) (localCapMap ℓ g θ C f m z)) ∧
    ∀ (t w : I), t ≠ w → ∀ (n : ℤ)
      (d : (pull ℓ g).obj (B t n).obj ⟶ (pull ℓ g).obj (B w (n - 1)).obj), d = 0

/-- Every support operator is the indicated block of the total stalk
operator in the chosen coordinates. -/
def SupportCapBlock (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} {C : Db ℓ X}
    {B P : ℤ → Heart ℓ X} (r : ∀ n, Retract (B n) (P n)) (x : X)
    (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j))
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)] : Prop :=
  let D := fun j : ℤ => supportRow ℓ P x (-j)
  ∀ (j : ℤ) (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : supportRow ℓ B x (-j)),
    a • z = supportRowMap ℓ x (-j) (fun n => (r n).r)
      (e (a • e.symm (DirectSum.of D j (supportRowMap ℓ x (-j) (fun n => (r n).i) z))) j)

/-- Choose common coordinates before taking the support pieces. Local Hom
vanishing on the pointed bases suffices for the support layer comparison. -/
def SupportCapRowsStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (h : HasMiddleCut ℓ X 0) (C : Db ℓ X), VanishingSteps ℓ X h C →
    let P := fun n => (perverseCohomology ℓ X h n).obj C
    ∃ (a : ∀ n, (P n).obj⟦-n⟧ ⟶ C) (b : ∀ n, C ⟶ (P n).obj⟦-n⟧),
      PerverseSum ℓ C P a b ∧ ∀ x : X,
      ∃ e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j),
        StalkRowCoordinates ℓ C P a b x e ∧
        ∀ (I : Type v) [PartialOrder I] [Fintype I] (i : I) (k : ℤ)
          (B : I → ℤ → Heart ℓ X) (r : ∀ t n, Retract (B t n) (P n)),
          PerversePartition ℓ r →
          (∀ t, ¬ i < t → ∀ m : ℤ, m ≠ -k → ∀ n,
            IsZero ((stalk ℓ X x m).obj (B t n).obj)) →
          ∀ (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V],
          let A := ExteriorAlgebra (PadicAlgCl ℓ) V
          let H := stalkTotal ℓ C x
          let J := {t : I // i < t}
          ∀ [Module.Finite (PadicAlgCl ℓ) H] [Module A H] [IsScalarTower (PadicAlgCl ℓ) A H],
            SupportCapLift ℓ C P B x V →
            ∃ _ : ∀ t m, Module A (supportRow ℓ (B t) x m),
              (∀ t m, IsScalarTower (PadicAlgCl ℓ) A (supportRow ℓ (B t) x m)) ∧
              (∀ t m, RowLowering ℓ (B t) x m V) ∧ (∀ t, SupportCapBlock ℓ (r t) x e V) ∧
              SupportLayers A H (supportRow ℓ (B i) x (-k)) k J
                (fun t => supportRow ℓ (B t.val) x)

end Langlands.Ngo.Support
