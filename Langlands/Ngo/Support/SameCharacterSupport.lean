import Langlands.Ngo.Support.SupportEstimate
import Langlands.Ngo.Support.FiberDuality
import Langlands.Ngo.Support.DeltaRegularity
import Langlands.Geometry.Perverse.PureConstituents

/-! # Weak support and ordinary top degree in a fixed character -/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry

universe u v

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Minimum defect on a support. The relation can describe the affine dimension
of a group scheme or the strata of the Picard stack on the Hitchin base. -/
def MinimumDefect {X : Scheme.{u}} (D : X → ℕ → Prop) (Z : Set X) (δ : ℕ) : Prop :=
  (∃ x ∈ Z, D x δ) ∧ ∀ x ∈ Z, ∀ e, D x e → δ ≤ e

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
  (h : HasMiddleCut ℓ X 0) (C : Db ℓ X)

/-- The inputs on one support, at the minimum of the defect function there. -/
def SupportGeometryAt (Z : Set X) (s d δ : ℕ) : Prop :=
  ∃ z : ℕ, topologicalKrullDim Z = (z : ℕ∞) ∧ schemeCodim Z + (z : ℕ∞) = (s : ℕ∞) ∧
    (∀ T : Heart ℓ X, Simple T → closedSupport ℓ T.obj = Z → GenericSupportForm ℓ T z) ∧
    FreeSupportAction ℓ h C Z z d δ

/-- The weak estimate tests one actual support at a time. -/
def WeakSupportAt (Y : Modules ℓ X) (Z : Set X) (δ : ℕ) : Prop :=
  schemeCodim Z ≤ (δ : ℕ∞) ∧ (schemeCodim Z = (δ : ℕ∞) → LocalSupportFactor ℓ Z Y)

variable {K : Type u} [Field K] [IsSepClosed K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K)))
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]

/-- The coefficient endomorphism on the geometric direct image. -/
def supportScalar (A : Db ℓ S.left) (c : PadicAlgCl ℓ) : A ⟶ A :=
  (ρ_ A).inv ≫ A ◁ fiberScalar ℓ S c ≫ (ρ_ A).hom

/-- The largest direct summand of `H A` on which the finite quotient acts
through `κ`, expressed by factorization of all eigenmaps. -/
def IsCharacterPiece {Γ : Type v} [CommGroup Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    {D : Type*} [Category* D] (H : Db ℓ S.left ⥤ D) (A : Db ℓ S.left)
    (ρ : Γ →* End (H.obj A)) (B : D) : Prop :=
  ∃ r : Retract B (H.obj A),
    (∀ g, r.i ≫ (ρ g).asHom = r.i ≫ H.map (supportScalar ℓ S A (κ g).val)) ∧
    ∀ (E : D) (j : E ⟶ H.obj A),
      (∀ g, j ≫ (ρ g).asHom = j ≫ H.map (supportScalar ℓ S A (κ g).val)) →
      ∃ t : E ⟶ B, t ≫ r.i = j

/-- Realization of a single character on the perverse degrees and ordinary
top sheaf of a retract of the unshifted direct image. No strict action on the
derived object is required. -/
def CharacterRealization [TopologicalSpace.NoetherianSpace S.left]
    (hS : HasMiddleCut ℓ S.left 0) {Γ : Type v} [CommGroup Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    (A B : Db ℓ S.left) (d : ℕ)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left hS n).obj A))
    (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)) : Prop :=
  Nonempty (Retract B A) ∧
  (∀ n, IsCharacterPiece ℓ S κ (perverseCohomology ℓ S.left hS n) A (ρ n)
    ((perverseCohomology ℓ S.left hS n).obj B)) ∧
  IsCharacterPiece ℓ S κ (ordinary ℓ S.left (2 * (d : ℤ))) A τ
    ((ordinary ℓ S.left (2 * (d : ℤ))).obj B)

/-- Conditional form of §7.2.3 independent of the choices of realizations of
both isotypic pieces. The support inputs are needed only for the support tested. -/
def SameCharacterSupportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left] (hS : HasMiddleCut ℓ S.left 0)
    (Γ : Type v) [CommGroup Γ] [Finite Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    (A B : Db ℓ S.left) (s d : ℕ) (D : S.left → ℕ → Prop)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left hS n).obj A))
    (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
    CharacterRealization ℓ S hS κ A B d ρ τ → topologicalKrullDim S.left = (s : ℕ∞) →
    GeometricFactorSplitting ℓ hS B → SectorSymmetry ℓ hS B s d → OrdinaryCeiling ℓ A d →
    ∀ (n : ℤ) (P : Heart ℓ S.left) (Y : Modules ℓ S.left),
      IsCharacterPiece ℓ S κ (perverseCohomology ℓ S.left hS n) A (ρ n) P →
      IsCharacterPiece ℓ S κ (ordinary ℓ S.left (2 * (d : ℤ))) A τ Y →
      OnSimpleSubquotients (fun T => ∀ δ, MinimumDefect D (closedSupport ℓ T.obj) δ →
        SupportGeometryAt ℓ hS B (closedSupport ℓ T.obj) s d δ →
        WeakSupportAt ℓ Y (closedSupport ℓ T.obj) δ) P

end Langlands.Ngo.Support
