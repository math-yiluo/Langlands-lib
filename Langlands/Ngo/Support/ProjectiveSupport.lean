import Langlands.Ngo.Support.FibrationGeometry
import Langlands.Ngo.Support.AffineDimensionSpecialization
import Langlands.Ngo.Support.ConstantSelfDuality
import Langlands.Ngo.Support.SupportSplitting
import Langlands.Ngo.Support.StableSupportMeeting

/-! # The weak and regular support conclusions for a projective fibration -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Support

open GroupScheme AbelianScheme

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Geometric input on a single support. Compute the rank for the exterior
action from the affine part of the neutral fibre at its generic point. -/
def SupportGeometryAtGeneric (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0) (B : Db ℓ X)
    (Q : CommGroupScheme X) (Z : Set X) (s d : ℕ) : Prop :=
  ∀ x, IsGenericPoint x Z → ∀ δ, HasAffineDimensionAt Q x δ →
    SupportGeometryAt ℓ h B Z s d δ

/-- The weak inequality and equality case at the unique minimum. Regularity
implies the direct factor assertion, hence full support when the top is lisse. -/
def SchemeSupportAt (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (Q : CommGroupScheme X)
    (Y : Modules ℓ X) (Z : Set X) : Prop :=
  (∃! δ, HasMinimumAffineDimension Q Z δ) ∧
  (∀ δ, HasMinimumAffineDimension Q Z δ → WeakSupportAt ℓ Y Z δ) ∧
  (IsDeltaRegular Q → LocalSupportFactor ℓ Z Y ∧
    (ProEtale.IsLocallyFree (coeff ℓ X) Y → Z = Set.univ))

/-- Conditional projective form of §§7.2.1–2 on the full geometric image
or on a chosen geometric retract. Regularity is only used for the last
implication in `SchemeSupportAt`. -/
def ProjectiveSupportStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (M S : Over (Spec (.of k)))
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (f : M ⟶ S) (P : CommGroupScheme S.left) (a : SchemeAction P.toGrp (Over.mk f.left))
    (s d : ℕ) (r : PushStable ℓ f.left) (ι : PadicAlgCl ℓ →+* ℂ),
    letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
    let X := geometricFiberOver S
    let b : X.left ⟶ S.left := S.hom.geometricFiberProj
    let Q := (CommGroupScheme.baseChange b).obj P
    let h := hasMiddleCut (AlgebraicClosure k)
      (.inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩) ℓ Fact.out X.left X.hom 0
    let D := (push ℓ f.left r).obj (𝟙_ (Db ℓ M.left))
    let A := (pull ℓ b).obj D
    IrreducibleSpace X.left → topologicalKrullDim X.left = (s : ℕ∞) →
    ProjectivePureFibrationGeometry P (Over.mk f.left) a d →
    HasEtaleLocalPolarizedTateFibers ℓ Q → ConstantSelfDual ℓ M (s + d) →
    FilteredPerverseCohomology ι S D → SplitPerverseDegrees ℓ h A → OrdinaryCeiling ℓ A d →
      topologicalKrullDim ((Over.pullback b).obj (Over.mk f.left)).left = ((s + d : ℕ) : ℕ∞) ∧
      ArithmeticPure ι 0 S D ∧ (IsDeltaRegular P → IsDeltaRegular Q) ∧
      ∀ B : Db ℓ X.left, Nonempty (Retract B A) → SectorSymmetry ℓ h B s d →
        ∀ (n : ℤ) (T : Heart ℓ X.left),
          IsSupportFactor ℓ T ((perverseCohomology ℓ X.left h n).obj B) →
          SupportGeometryAtGeneric ℓ h B Q (closedSupport ℓ T.obj) s d →
          SchemeSupportAt ℓ Q ((ordinary ℓ X.left (2 * (d : ℤ))).obj B) (closedSupport ℓ T.obj)

end Langlands.Ngo.Support
