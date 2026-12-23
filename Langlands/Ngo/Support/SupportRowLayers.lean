import Langlands.Ngo.Support.SupportRowRetract
import Langlands.Ngo.Support.TriangularRows

/-! # The layers of the stalk filtration at one support -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- A simultaneous decomposition of the perverse objects, by the indicated
inclusions and projections. -/
def PerversePartition (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} {I : Type v} [Fintype I]
    {P : ℤ → Heart ℓ X} {B : I → ℤ → Heart ℓ X}
    (r : ∀ t n, Retract (B t n) (P n)) : Prop :=
  (∀ n, ∑ t, (r t n).r ≫ (r t n).i = 𝟙 (P n)) ∧
    ∀ n t w, t ≠ w → (r t n).i ≫ (r w n).r = 0

/-- The action on a summand is the compression of the whole-row action. -/
def RowRestriction (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (x : X) (m : ℤ)
    {B P : ℤ → Heart ℓ X} (r : ∀ n, Retract (B n) (P n))
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ P x m)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)] : Prop :=
  ∀ a : ExteriorAlgebra (PadicAlgCl ℓ) V, ∀ z : supportRow ℓ B x m,
    a • z = supportRowMap ℓ x m (fun n => (r n).r)
      (a • supportRowMap ℓ x m (fun n => (r n).i) z)

/-- With triangular generators and support-preserving diagonal blocks, the
layers away from the exceptional degree are the rows of strict supersets.
The distinguished row is a retract of the exceptional layer. -/
def SupportRowLayersStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (x : X) (C : Db ℓ X)
    (I : Type v) [PartialOrder I] [Fintype I] (i : I) (k : ℤ)
    (P : ℤ → Heart ℓ X) (B : I → ℤ → Heart ℓ X) (r : ∀ t n, Retract (B t n) (P n)),
    PerversePartition ℓ r →
    (∀ (t : I), ¬ i < t → ∀ m : ℤ, m ≠ -k → ∀ n,
      IsZero ((stalk ℓ X x m).obj (B t n).obj)) →
    ∀ (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V],
    let A := ExteriorAlgebra (PadicAlgCl ℓ) V
    let H := stalkTotal ℓ C x
    let D := supportRow ℓ P x
    let J := {t : I // i < t}
    ∀ [Module.Finite (PadicAlgCl ℓ) H] [Module A H] [IsScalarTower (PadicAlgCl ℓ) A H]
      [∀ m, Module A (D m)] [∀ m, IsScalarTower (PadicAlgCl ℓ) A (D m)]
      (e : H ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, D (-j)),
      TriangularGenerators V e → (∀ m, RowLowering ℓ P x m V) →
      (∀ t m, CommutesWithGenerators V ((supportRowMap ℓ x m fun n => (r t n).i).comp
        (supportRowMap ℓ x m fun n => (r t n).r))) →
      ∃ _ : ∀ t m, Module A (supportRow ℓ (B t) x m),
        (∀ t m, IsScalarTower (PadicAlgCl ℓ) A (supportRow ℓ (B t) x m)) ∧
        (∀ t m, RowLowering ℓ (B t) x m V) ∧ (∀ t m, RowRestriction ℓ x m (r t) V) ∧
        SupportLayers A H (supportRow ℓ (B i) x (-k)) k J
          (fun t => supportRow ℓ (B t.val) x)

end Langlands.Ngo.Support
