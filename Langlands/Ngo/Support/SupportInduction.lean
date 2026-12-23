import Langlands.Ngo.Support.SupportNeighborhood
import Langlands.Ngo.Support.SupportCapRows

/-! # Support freeness over a specified locus -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
  (h : HasMiddleCut ℓ X 0) (C : Db ℓ X)

/-- Supports meeting the test locus. This subfamily is closed under passing
to larger occurring supports. -/
abbrev meetingSupports (W : Set X) :=
  {i : occurringSupports ℓ h C // (i.val ∩ W).Nonempty}

/-- After choices of points and coordinates, construct the actions on the
rows. Transfer of freeness from strictly larger supports is tested on these
actions. The rank parameter is the dimension of the abelian Tate space. -/
def SupportInductionStep (W : Set X)
    (B : occurringSupports ℓ h C → ℤ → Heart ℓ X)
    (r : ∀ t n, Retract (B t n) ((perverseCohomology ℓ X h n).obj C))
    (z : occurringSupports ℓ h C → ℕ) (y : meetingSupports ℓ h C W → X)
    (e : ∀ i, stalkTotal ℓ C (y i) ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ,
      supportRow ℓ (fun n => (perverseCohomology ℓ X h n).obj C) (y i) (-j)) : Prop :=
  let I := occurringSupports ℓ h C
  let J := meetingSupports ℓ h C W
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  ∀ (d : ℕ) (δ : J → ℕ) (V : J → Type (u+1))
    [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
    [∀ i, Module.Finite (PadicAlgCl ℓ) (V i)],
    let A := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
    let H := fun i => stalkTotal ℓ C (y i)
    let R := fun i (t : I) => supportRow ℓ (B t) (y i)
    let M := fun i : J => R i i.val (-(z i.val : ℤ))
    ∀ [∀ i, Module (A i) (H i)] [∀ i, IsScalarTower (PadicAlgCl ℓ) (A i) (H i)]
      [∀ i, Module.Finite (PadicAlgCl ℓ) (H i)] [∀ i, Module.Free (A i) (H i)],
      (∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) →
      (∀ i, SupportCapLift ℓ C P B (y i) (V i)) →
      ∃ _ : ∀ i t m, Module (A i) (R i t m),
        (∀ i t m, IsScalarTower (PadicAlgCl ℓ) (A i) (R i t m)) ∧
        (∀ i t m, RowLowering ℓ (B t) (y i) m (V i)) ∧
        (∀ i t, SupportCapBlock ℓ (r t) (y i) (e i) (V i)) ∧
        ((∀ i t : J, i.val < t.val → Module.Free (A t) (M t) →
          ∀ m, Module.Free (A i) (R i t.val m)) →
          ∀ i : J, Module.Free (A i) (M i) ∧
            FreeSupportAction ℓ h C i.val.val (z i.val) d (δ i))

/-- Joint support and perverse decompositions with an open for each
support. Only the supports meeting `W` require pointwise actions. -/
def SupportInductionStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (h : HasMiddleCut ℓ X 0) (A C : Db ℓ X), Retract C A →
    SplitPerverseDegrees ℓ h A → VanishingSteps ℓ X h C →
    let I := occurringSupports ℓ h C
    let P := fun n => (perverseCohomology ℓ X h n).obj C
    ∃ (_ : Fintype I) (B : I → ℤ → Heart ℓ X) (r : ∀ t n, Retract (B t n) (P n))
      (a : ∀ n, (P n).obj⟦-n⟧ ⟶ C) (b : ∀ n, C ⟶ (P n).obj⟦-n⟧)
      (x : I → X) (z : I → ℕ) (U : I → X.Opens),
      PerversePartition ℓ r ∧ PerverseSum ℓ C P a b ∧
      (∀ i, SupportPieces ℓ h C i.val (B i) ∧ (∀ n, ExactSupportSum ℓ i.val (B i n)) ∧
        IsGenericPoint (x i) i.val ∧ topologicalKrullDim i.val = (z i : ℕ∞) ∧ x i ∈ U i ∧
        ∀ w ∈ i.val ∩ (U i : Set X), SupportRowAt ℓ h C B i (z i) w) ∧
      ∀ (W : Set X) (y : meetingSupports ℓ h C W → X),
        (∀ i, y i ∈ i.val.val ∩ (U i.val : Set X)) →
        ∃ e : ∀ i, stalkTotal ℓ C (y i) ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P (y i) (-j),
          (∀ i, StalkRowCoordinates ℓ C P a b (y i) (e i)) ∧
          SupportInductionStep ℓ h C W B r z y e

end Langlands.Ngo.Support
