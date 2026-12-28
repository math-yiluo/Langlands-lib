import Langlands.Ngo.Support.SupportInduction
import Langlands.Ngo.Nonstandard.RowSpecialization
import Langlands.Ngo.Nonstandard.EquivariantCaps

/-! # Support induction for a character at closed points -/

noncomputable section

universe u v w z

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse Langlands.AbelianScheme
open Langlands.Ngo.Nonstandard (HasRowSpecialization HasEquivariantCaps)

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

set_option maxHeartbeats 1500000

/-- Restrict a chosen ambient exterior action to the summand and read off
the blocks in perverse coordinates. The transfer test is on these blocks. -/
def ClosedCapRows (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    (h : HasMiddleCut ℓ X 0) (A C : Db ℓ X) (c : Retract C A) (W : Set X)
    (B : occurringSupports ℓ h C → ℤ → Heart ℓ X)
    (r : ∀ t n, Retract (B t n) ((perverseCohomology ℓ X h n).obj C))
    (d : ℕ) (n δ : meetingSupports ℓ h C W → ℕ) (y : meetingSupports ℓ h C W → X)
    (e : ∀ i, stalkTotal ℓ C (y i) ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ,
      supportRow ℓ (fun m => (perverseCohomology ℓ X h m).obj C) (y i) (-j))
    (V : meetingSupports ℓ h C W → Type (u+1))
    [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
    [∀ i, Module (ExteriorAlgebra (PadicAlgCl ℓ) (V i)) (stalkTotal ℓ A (y i))] : Prop :=
  let J := meetingSupports ℓ h C W
  let F := PadicAlgCl ℓ
  let E := fun i => ExteriorAlgebra F (V i)
  let H := fun i => stalkTotal ℓ A (y i)
  let T := fun i => stalkTotal ℓ C (y i)
  let R := fun i t => supportRow ℓ (B t) (y i)
  ∃ _ : ∀ i, Module (E i) (T i),
    (∀ i, IsScalarTower F (E i) (T i)) ∧ (∀ i, Module.Free (E i) (T i)) ∧
    (∀ i (a : E i) (v : T i), stalkTotalMap ℓ (y i) c.i (a • v) =
      a • stalkTotalMap ℓ (y i) c.i v) ∧
    (∀ i (a : E i) (v : H i), stalkTotalMap ℓ (y i) c.r (a • v) =
      a • stalkTotalMap ℓ (y i) c.r v) ∧
    ∃ _ : ∀ i t m, Module (E i) (R i t m),
      (∀ i t m, IsScalarTower F (E i) (R i t m)) ∧
      (∀ i t m, RowLowering ℓ (B t) (y i) m (V i)) ∧
      (∀ i t, SupportCapBlock ℓ (r t) (y i) (e i) (V i)) ∧
      ((∀ i t : J, i.val < t.val → HasRowSpecialization.{u,w,z} ℓ (B t.val) (y i) (y t)
        (-(n t : ℤ)) (V i) (V t)) →
        ∀ i : J, Module.Free (E i) (R i i.val (-(n i : ℤ))) ∧
          FreeSupportAction ℓ h C i.val.val (n i) d (δ i))

/-- Choose closed points of the right affine dimension in arbitrarily small
support neighbourhoods. For equivariant generators there, transfer from
larger supports suffices for freeness on each support meeting the open. -/
def ClosedInductionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)], IsFiniteOrGeometric K →
  ∀ (S G : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    (g : G ⟶ S) (h : HasMiddleCut ℓ S.left 0) (A C : Db ℓ S.left) (c : Retract C A)
    (Γ : Type v) [CommGroup Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ) (φ : Γ → End A),
    FreeCharacterStalks ℓ S κ φ c → SplitPerverseDegrees ℓ h A → VanishingSteps ℓ S.left h C →
    let U := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g
    ∀ b : U.obj A ⟶ U.obj A, (∀ t, b ≫ U.map (φ t).asHom = U.map (φ t).asHom ≫ b) →
    let ψ : Γ ⊕ Γ → End A := Sum.elim φ (fun t => End.of (supportScalar ℓ S A (κ t).val))
    (∀ t, b ≫ U.map (ψ t).asHom = U.map (ψ t).asHom ≫ b) ∧
    ∀ (P : CommGroupScheme S.left) (d : ℕ), SmoothOfRelativeDimension d P.X.hom →
    ∀ (W : Set S.left), IsOpen W →
    let I := occurringSupports ℓ h C
    let J := meetingSupports ℓ h C W
    let D := fun n => (perverseCohomology ℓ S.left h n).obj C
    ∃ (_ : Fintype I) (B : I → ℤ → Heart ℓ S.left) (r : ∀ t n, Retract (B t n) (D n))
      (s : ∀ n, (D n).obj⟦-n⟧ ⟶ C) (q : ∀ n, C ⟶ (D n).obj⟦-n⟧)
      (x : J → S.left) (n δ : J → ℕ),
      PerversePartition ℓ r ∧ PerverseSum ℓ C D s q ∧ (∀ t m, ExactSupportSum ℓ t.val (B t m)) ∧
      (∀ i : J, IsGenericPoint (x i) i.val.val ∧ topologicalKrullDim i.val.val = (n i : ℕ∞) ∧
        HasAffineDimensionAt P (x i) (δ i) ∧ HasMinimumAffineDimension P i.val.val (δ i)) ∧
      ∀ O : J → S.left.Opens, (∀ i, x i ∈ O i) →
      ∃ r₀ : J → (point K ⟶ S),
        let y := fun i => (r₀ i).left (closedPoint K)
        (∀ i, IsClosed ({y i} : Set S.left) ∧ y i ∈ i.val.val ∩ W ∧ y i ∈ O i ∧
          HasAffineDimensionAt P (y i) (δ i) ∧ SupportRowAt ℓ h C B i.val (n i) (y i)) ∧
        ∃ e : ∀ i, stalkTotal ℓ C (y i) ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ D (y i) (-j),
          (∀ i, StalkRowCoordinates ℓ C D s q (y i) (e i)) ∧
          ∀ (V : J → Type (u+1)) [∀ i, AddCommGroup (V i)] [∀ i, Module (PadicAlgCl ℓ) (V i)]
            [∀ i, Module.Finite (PadicAlgCl ℓ) (V i)],
            let E := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
            let H := fun i => stalkTotal ℓ A (y i)
            ∀ [∀ i, Module (E i) (H i)] [∀ i, IsScalarTower (PadicAlgCl ℓ) (E i) (H i)]
              [∀ i, Module.Finite (PadicAlgCl ℓ) (H i)] [∀ i, Module.Free (E i) (H i)],
              (∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) →
              (∀ i, HasEquivariantCaps ℓ ψ (y i) (V i)) →
              ClosedCapRows.{u,w,z} ℓ h A C c W B r d n δ y e V

end Langlands.Ngo.Support
