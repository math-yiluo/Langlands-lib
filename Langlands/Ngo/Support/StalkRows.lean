import Langlands.Ngo.Support.PerverseTriangular
import Langlands.Geometry.Perverse.MiddleAmplitudeProof

/-! # Ordinary stalk coordinates of a perverse splitting -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

/-- One ordinary stalk group of a bounded complex. -/
abbrev stalkSpace (C : Db ℓ X) (x : X) (m : ℤ) := ((stalk ℓ X x m).obj C : Type (u+1))

/-- The shifted summands form a finite biproduct, written with zero
projections outside a bounded interval. -/
def PerverseSum (C : Db ℓ X) (B : ℤ → Heart ℓ X)
    (a : ∀ n, (B n).obj⟦-n⟧ ⟶ C) (b : ∀ n, C ⟶ (B n).obj⟦-n⟧) : Prop :=
  (∀ n, a n ≫ b n = 𝟙 _) ∧
  (∀ n t, n ≠ t → a n ≫ b t = 0) ∧
  ∃ l r : ℤ, (∀ n, n ∉ Set.Icc l r → b n = 0) ∧
    ∑ j : Set.Icc l r, b j.val ≫ a j.val = 𝟙 C

variable [TopologicalSpace.NoetherianSpace X]

/-- The shift convention identifying a homogeneous cell with a stalk
in total degree `m = n - i`. -/
def cellShift (B : ℤ → Heart ℓ X) (x : X) (i n m : ℤ) (h : n - i = m) :
    stalkSpace ℓ ((B n).obj⟦-n⟧) x m ≃ₗ[PadicAlgCl ℓ] rowCell ℓ B x i n :=
  ((stalkShiftIso ℓ X (B n).obj x (-n) m) ≪≫
    eqToIso (congrArg (fun d => (stalk ℓ X x d).obj (B n).obj)
      (show -n + m = -i by omega))).toLinearEquiv

/-- Coordinates of a splitting in both directions on single homogeneous
inputs. An input of total degree `m` has at most one column in each row. -/
def StalkRowCoordinates (C : Db ℓ X) (B : ℤ → Heart ℓ X)
    (a : ∀ n, (B n).obj⟦-n⟧ ⟶ C) (b : ∀ n, C ⟶ (B n).obj⟦-n⟧) (x : X)
    (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ i : ℤ, supportRow ℓ B x (-i)) : Prop :=
  let D := fun i : ℤ => supportRow ℓ B x (-i)
  ∀ (i n m : ℤ) (h : n - i = m),
    (∀ z : rowCell ℓ B x i n,
      e.symm (DirectSum.of D i (DirectSum.of (rowCell ℓ B x i) n z)) =
        DirectSum.of (stalkSpace ℓ C x) m
          (((stalk ℓ X x m).map (a n)) ((cellShift ℓ B x i n m h).symm z))) ∧
    (∀ z : stalkSpace ℓ C x m, e (DirectSum.of (stalkSpace ℓ C x) m z) i =
      DirectSum.of (rowCell ℓ B x i) n
        (cellShift ℓ B x i n m h (((stalk ℓ X x m).map (b n)) z)))

/-- Split the perverse degrees once on the base, and use that splitting
to coordinatize the total ordinary stalk at every point. -/
def StalkRowsStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (h : HasMiddleCut ℓ X 0) (C : Db ℓ X), VanishingSteps ℓ X h C →
    let B := fun n => (perverseCohomology ℓ X h n).obj C
    ∃ (a : ∀ n, (B n).obj⟦-n⟧ ⟶ C) (b : ∀ n, C ⟶ (B n).obj⟦-n⟧),
      PerverseSum ℓ C B a b ∧ ∀ x : X,
        ∃ e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ i : ℤ, supportRow ℓ B x (-i),
          StalkRowCoordinates ℓ C B a b x e

end Langlands.Ngo.Support
