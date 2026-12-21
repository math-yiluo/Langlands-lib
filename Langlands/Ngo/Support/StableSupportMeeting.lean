import Langlands.Ngo.Support.SameCharacterSupport
import Langlands.Ngo.Nonstandard.SupportRestriction

/-! # Full support of stable constituents meeting the good open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry

universe u v

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- The good open only meets strata whose codimension bound holds there.
No condition is imposed on the complement. -/
def GoodDefectBound {U X : Scheme.{u}} (j : U ⟶ X) (D : X → ℕ → Prop) : Prop :=
  ∀ x ∈ Set.range j.base, ∃ e, D x e ∧ (e : ℕ∞) ≤ Order.coheight x

/-- Only the supports meeting the good open need the geometric inputs. -/
def SupportGeometryMeeting (ℓ : ℕ) [Fact ℓ.Prime] {U X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0) (B : Db ℓ X)
    (s d : ℕ) (D : X → ℕ → Prop) (j : U ⟶ X) (P : Heart ℓ X) : Prop :=
  OnSimpleSubquotients (fun T => (closedSupport ℓ T.obj ∩ Set.range j.base).Nonempty →
    ∀ δ, MinimumDefect D (closedSupport ℓ T.obj) δ →
      SupportGeometryAt ℓ h B (closedSupport ℓ T.obj) s d δ) P

/-- Geometric reduction of §7.8.3 with the trivial character and lisse stable
top sheaf. The conclusion is the support test used for restriction to the good open. -/
def StableSupportMeetingStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)], IsFiniteOrGeometric K →
  ∀ (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [IsSeparated S.hom] [TopologicalSpace.NoetherianSpace S.left] [IrreducibleSpace S.left]
    (hS : HasMiddleCut ℓ S.left 0) (Γ : Type v) [CommGroup Γ] [Finite Γ]
    (A B : Db ℓ S.left) (s d : ℕ) (D : S.left → ℕ → Prop)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left hS n).obj A))
    (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
    CharacterRealization ℓ S hS 1 A B d ρ τ → topologicalKrullDim S.left = (s : ℕ∞) →
    GeometricFactorSplitting ℓ hS B → SectorSymmetry ℓ hS B s d → OrdinaryCeiling ℓ A d →
    ∀ (n : ℤ) (P : Heart ℓ S.left) (Y : Modules ℓ S.left),
      IsCharacterPiece ℓ S 1 (perverseCohomology ℓ S.left hS n) A (ρ n) P →
      IsCharacterPiece ℓ S 1 (ordinary ℓ S.left (2 * (d : ℤ))) A τ Y →
      ProEtale.IsLocallyFree (coeff ℓ S.left) Y →
      ∀ (U : Scheme.{u}) (j : U ⟶ S.left) [IsOpenImmersion j], GoodDefectBound j D →
        SupportGeometryMeeting ℓ hS B s d D j P → Nonstandard.FullSupportMeeting j P

end Langlands.Ngo.Support
