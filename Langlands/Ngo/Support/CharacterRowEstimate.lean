import Langlands.Ngo.Support.CharacterSymmetry
import Langlands.Ngo.Support.CharacterStalk
import Langlands.Ngo.Support.SupportInduction

/-! # From free support rows to the estimates in a fixed character -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

set_option maxHeartbeats 900000

/-- Amplitude in the common retract and weak support for any realizations
of the two character pieces, tested on supports meeting `W`. -/
def CharacterRowBounds (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left] (h : HasMiddleCut ℓ S.left 0)
    {Γ : Type v} [CommGroup Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    (A C : Db ℓ S.left) (d : ℕ)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left h n).obj A))
    (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A))
    (W : Set S.left) (D : S.left → ℕ → Prop) : Prop :=
  ∀ (n : ℤ) (P : Heart ℓ S.left) (Y : Modules ℓ S.left),
    IsCharacterPiece ℓ S κ (perverseCohomology ℓ S.left h n) A (ρ n) P →
    IsCharacterPiece ℓ S κ (ordinary ℓ S.left (2 * (d : ℤ))) A τ Y →
    OnSimpleSubquotients (fun T => (closedSupport ℓ T.obj ∩ W).Nonempty →
      ∀ δ, MinimumDefect D (closedSupport ℓ T.obj) δ →
        2 * ((d : ℤ) - δ) ≤ amplitude (supportOccurrences ℓ h C (closedSupport ℓ T.obj)) ∧
        WeakSupportAt ℓ Y (closedSupport ℓ T.obj) δ) P

/-- Choose the simultaneous character retract before testing for free
exterior actions. The support geometry and the symmetry on this retract
follow from the base and the hypotheses on the ambient complex. -/
def CharacterRowEstimateStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)], IsFiniteOrGeometric K →
  ∀ (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [IsSeparated S.hom] [TopologicalSpace.NoetherianSpace S.left] [IrreducibleSpace S.left]
    (h : HasMiddleCut ℓ S.left 0) (Γ : Type v) [CommGroup Γ] [Finite Γ]
    (κ : Γ →* (PadicAlgCl ℓ)ˣ) (A : Db ℓ S.left) (s d : ℕ) (φ : Γ → End A)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left h n).obj A))
    (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
    (∀ n g, (perverseCohomology ℓ S.left h n).mapEnd A (φ g) = ρ n g) →
    (∀ g, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A (φ g) = τ g) →
    topologicalKrullDim S.left = (s : ℕ∞) → SplitPerverseDegrees ℓ h A →
    VanishingSteps ℓ S.left h A → EquivariantReflection ℓ h A s d ρ → OrdinaryCeiling ℓ A d →
    ∃ (C : Db ℓ S.left) (c : Retract C A),
      CharacterRealization ℓ S h κ A C d ρ τ ∧ FreeCharacterStalks ℓ S κ φ c ∧
      VanishingSteps ℓ S.left h C ∧
      ∀ (W : Set S.left) (D : S.left → ℕ → Prop),
        (∀ (i : meetingSupports ℓ h C W) (z δ : ℕ), topologicalKrullDim i.val.val = (z : ℕ∞) →
          MinimumDefect D i.val.val δ → FreeSupportAction ℓ h C i.val.val z d δ) →
        CharacterRowBounds ℓ S h κ A C d ρ τ W D

end Langlands.Ngo.Support
