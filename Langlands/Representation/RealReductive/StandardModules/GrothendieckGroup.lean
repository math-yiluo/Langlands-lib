import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.Archimedean.GKCompositionSeries
import Langlands.VirtualRepresentation.Integral

/-! # The finite-length Harish-Chandra Grothendieck group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.VirtualRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A complex vector space with compatible actions of `K` and `𝔤_ℂ`, for the pair of `R`. -/
structure GKModule (R : RealReductiveGroup 𝔸 G) where
  Space : Type w
  [addCommGroup : AddCommGroup Space]
  [complexModule : Module ℂ Space]
  compactAction : Representation ℂ R.maximalCompact Space
  lieAction : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Space
  compatible : R.IsGKModule compactAction lieAction

attribute [instance] GKModule.addCommGroup GKModule.complexModule

namespace GKModule

variable {R : RealReductiveGroup 𝔸 G}

/-- A linear map commutes with the compact action and with the Lie action. -/
def IsIntertwiner (X : GKModule.{u, v, w} R) (Y : GKModule.{u, v, w'} R)
    (f : X.Space →ₗ[ℂ] Y.Space) : Prop :=
  (∀ (k : R.maximalCompact) (x : X.Space), f (X.compactAction k x) = Y.compactAction k (f x)) ∧
    ∀ (Z : R.complexLieAlgebra) (x : X.Space), f (X.lieAction Z x) = Y.lieAction Z (f x)

/-- Isomorphism of the two algebraic actions. -/
def IsEquivalent (X : GKModule.{u, v, w} R) (Y : GKModule.{u, v, w'} R) : Prop :=
  ∃ e : X.Space ≃ₗ[ℂ] Y.Space, X.IsIntertwiner Y e.toLinearMap

/-- Finite multiplicities for the action of `K`. -/
abbrev IsAdmissible (X : GKModule.{u, v, w} R) : Prop :=
  IsAdmissibleGKModule X.compactAction

/-- Simplicity for the joint action of `K` and `𝔤_ℂ`. -/
abbrev IsIrreducible (X : GKModule.{u, v, w} R) : Prop :=
  IsIrreducibleGKModule X.compactAction X.lieAction

/-- The ascending and descending chain conditions on jointly stable subspaces. -/
def HasFiniteLength (X : GKModule.{u, v, w} R) : Prop :=
  WellFoundedLT (GKStableSubspaces X.compactAction X.lieAction) ∧
    WellFoundedGT (GKStableSubspaces X.compactAction X.lieAction)

/-- Short exactness of two `(𝔤_ℂ, K)`-intertwiners. -/
def IsShortExact {X Y Z : GKModule.{u, v, w} R}
    (f : X.Space →ₗ[ℂ] Y.Space) (g : Y.Space →ₗ[ℂ] Z.Space) : Prop :=
  X.IsIntertwiner Y f ∧ Y.IsIntertwiner Z g ∧
    Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g

/-- Package the compatible actions on the smooth `K`-finite vectors of `π`. -/
def ofRepresentation (π : FrechetRepresentation.{v, w} G)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π))
    (h : IsHarishChandraModuleOf R π ρ dπ) : GKModule.{u, v, w} R where
  Space := harishChandraSpace R π
  compactAction := ρ
  lieAction := dπ
  compatible := h.2.2

end GKModule

variable (R : RealReductiveGroup 𝔸 G)

/-- Admissible modules of finite length for the real Harish-Chandra pair. -/
abbrev FiniteLengthHarishChandraModule :=
  {X : GKModule.{u, v, w} R // X.IsAdmissible ∧ X.HasFiniteLength}

private def harishChandraIsoSetoid : Setoid (FiniteLengthHarishChandraModule.{u, v, w} R) where
  r X Y := X.val.IsEquivalent Y.val
  iseqv := by
    constructor
    · intro X
      exact ⟨LinearEquiv.refl ℂ X.val.Space, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro X Y ⟨e, hK, hLie⟩
      exact ⟨e.symm,
        fun k y => e.injective (by simpa using (hK k (e.symm y)).symm),
        fun Z y => e.injective (by simpa using (hLie Z (e.symm y)).symm)⟩
    · rintro X Y Z ⟨e, heK, heLie⟩ ⟨f, hfK, hfLie⟩
      exact ⟨e.trans f, fun k x => by
        change f (e (X.val.compactAction k x)) = Z.val.compactAction k (f (e x))
        rw [show e (X.val.compactAction k x) = _ from heK k x]
        exact hfK k (e x), fun A x => by
        change f (e (X.val.lieAction A x)) = Z.val.lieAction A (f (e x))
        rw [show e (X.val.lieAction A x) = _ from heLie A x]
        exact hfLie A (e x)⟩

/-- Genuine isomorphism classes of finite-length Harish-Chandra modules. -/
def HarishChandraIsoClass :=
  Quotient (harishChandraIsoSetoid.{u, v, w} R)

variable {R}

/-- The isomorphism class of a finite-length Harish-Chandra module. -/
def harishChandraIsoClass (X : FiniteLengthHarishChandraModule.{u, v, w} R) :
    HarishChandraIsoClass.{u, v, w} R :=
  Quotient.mk _ X

variable (R)

/-- The integral relations `[Y] - [X] - [Z]` from all short exact sequences
`0 → X → Y → Z → 0` of finite-length Harish-Chandra modules. -/
def grothendieckRelations : Submodule ℤ (IntegralLattice (HarishChandraIsoClass.{u, v, w} R)) :=
  Submodule.span ℤ {relation | ∃ (X Y Z : FiniteLengthHarishChandraModule.{u, v, w} R)
    (f : X.val.Space →ₗ[ℂ] Y.val.Space) (g : Y.val.Space →ₗ[ℂ] Z.val.Space),
    GKModule.IsShortExact f g ∧
      relation = generator (harishChandraIsoClass Y) - generator (harishChandraIsoClass X) -
        generator (harishChandraIsoClass Z)}

/-- The exact Grothendieck group of finite-length Harish-Chandra modules. -/
abbrev grothendieckGroup :=
  IntegralLattice (HarishChandraIsoClass.{u, v, w} R) ⧸ grothendieckRelations R

/-- The class `[X]` of a finite-length Harish-Chandra module. -/
def grothendieckGroup.ofObject (X : FiniteLengthHarishChandraModule.{u, v, w} R) :
    grothendieckGroup.{u, v, w} R :=
  (grothendieckRelations R).mkQ (generator (harishChandraIsoClass X))

end Langlands.RealReductive
