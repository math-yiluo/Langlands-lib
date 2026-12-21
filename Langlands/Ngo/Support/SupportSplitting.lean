import Langlands.Ngo.Support.SupportEstimate
import Langlands.Geometry.Perverse.FilteredWeightBounds
import Langlands.Geometry.Perverse.GeometricSplitting

/-! # Splitting simple geometric factors in a summand of a proper direct image -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- Semisimplicity on the geometric base in the form needed for the extraction
of a simple quotient of a subobject. The two maps split in the heart. -/
def SplitPerverseDegrees (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0) (A : Db ℓ X) : Prop :=
  ∀ n (L T : Heart ℓ X) (i : L ⟶ (perverseCohomology ℓ X h n).obj A) (p : L ⟶ T),
    Mono i → Epi p → Simple T → IsSplitMono i ∧ IsSplitEpi p

/-- Arithmetic purity on the source and a weight filtration on the arithmetic
direct image give the complex splitting after geometric pullback. Semisimplicity
of the geometric degrees then gives the required retract for every summand. -/
def SupportSplittingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (M S : Over (Spec (.of k)))
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (f : M ⟶ S) [IsProper f.left] (r : PushStable ℓ f.left) (ι : PadicAlgCl ℓ →+* ℂ),
    letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
    let D := (push ℓ f.left r).obj (𝟙_ (Db ℓ M.left))
    let X := geometricFiberOver S
    let h := hasMiddleCut (AlgebraicClosure k)
      (.inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩) ℓ Fact.out X.left X.hom 0
    let A : Db ℓ X.left := (pull ℓ S.hom.geometricFiberProj).obj D
    ArithmeticPure ι 0 M (𝟙_ (Db ℓ M.left)) → FilteredPerverseCohomology ι S D →
      ArithmeticPure ι 0 S D ∧ GradedPure ι 0 S D ∧
      ∀ B : Db ℓ X.left, Nonempty (Retract B A) → VanishingSteps ℓ X.left h B ∧
        (SplitPerverseDegrees ℓ h A → GeometricFactorSplitting ℓ h B)

end Langlands.Ngo.Support
