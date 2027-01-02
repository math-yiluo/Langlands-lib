import Langlands.Ngo.Support.RankedFreeAction
import Langlands.Ngo.Support.ProjectiveSupport
import Langlands.Ngo.Nonstandard.StrictStratum

/-! # Generic support geometry from the ranks of the cap models -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Support
open Geometry.Perverse Nonstandard Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

/-- At every simple support meeting the open, the rank at its generic point
uses the affine dimension of the neutral geometric fibre of `Q`. -/
def RankedSupportGeometryStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [PerfectField K],
    IsFiniteOrGeometric K → ringChar K ≠ ℓ →
    ∀ (X U : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] [IrreducibleSpace X]
      (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] [QuasiCompact π] (b d : ℕ),
      topologicalKrullDim X = (b : ℕ∞) →
    ∀ (Q : CommGroupScheme X), SmoothOfRelativeDimension d Q.X.hom →
    ∀ (h : HasMiddleCut ℓ X 0) (j : U ⟶ X) [IsOpenImmersion j] (H A C : Db ℓ X)
      (c : H ⊗ A ⟶ A) (e : Retract C A)
      (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)),
      IsAlternatingCoefficientPairing ℓ X _ ω → SplitPerverseDegrees ℓ h A →
      VanishingSteps ℓ X h C → H ◁ (e.r ≫ e.i) ≫ c = c ≫ (e.r ≫ e.i) →
      HasSimpleColumnTests π h c e ω j →
      (∀ x ∈ Set.range j.base, ∀ z : ℕ, topologicalKrullDim (closure ({x} : Set X)) = (z : ℕ∞) →
        HasShiftedCapChart h C x (-(z : ℤ))) →
      (∀ x ∈ Set.range j.base, ∀ δ, AbelianScheme.HasAffineDimensionAt Q x δ →
        HasRankedCapModelAt c ω x (2 * (d - δ))) →
      ∀ (n : ℤ) (T : Heart ℓ X), IsSupportFactor ℓ T ((perverseCohomology ℓ X h n).obj C) →
        (closedSupport ℓ T.obj ∩ Set.range j.base).Nonempty →
          SupportGeometryAtGeneric ℓ h C Q (closedSupport ℓ T.obj) b d

end Langlands.Ngo.Support
