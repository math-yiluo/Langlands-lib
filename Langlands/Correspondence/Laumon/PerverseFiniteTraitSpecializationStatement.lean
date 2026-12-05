import Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement
import Langlands.Correspondence.Laumon.FourierFiniteCycleStalks

/-!
# Specialization in degree `-1` for a perverse complex at a finite trait

Let `F` be a bounded constructible `ℚ̄_ℓ`-complex on the affine line `A` whose Weil realization is
perverse, and restrict it to the henselian trait of `A` at a finite point. On the identity
chart, the specialization map `Li^* F ⟶ Ψ(F)` induces, at the geometric special point `s̄`, a map
from the cohomology of the stalk `F_s̄` to that of the nearby stalk. In degree `-1` this map is
injective, because `𝓗⁻¹F` has no nonzero section supported on a closed point. Together with the
long exact sequence of the vanishing-cycles triangle, this injectivity gives the concentration of
the vanishing cycles in degree `-1` (Laumon 1987, (2.3.2)).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

local notation "Λ[" ℓ "]" => Profinite.padicAlgClRingObj ℓ

/-- At the geometric special point of the trait of the affine line at a finite point, the
specialization map of a complex with perverse Weil realization is injective on the cohomology of
the stalks in degree `-1`. The map is the stalk at `finiteFourierTargetPoint κ`, in degree `-1`,
of `nearbySpecialization` on the identity chart of `Spec (endRing κ)`, applied to the pullback of
`F` along `finiteFourierTargetTrait k κ a`. -/
def PerverseFiniteTraitSpecializationInjectiveStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (κ : Type u) [Field κ] [Algebra k κ] [Finite κ] (a : κ)
    (F : Dᵇc((fourierLine k).left)⟦Λ[ℓ]⟧),
    (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj F)) →
    Function.Injective
      ((DerivedCategory.homologyFunctor _ (-1)).map
        (pointComplexMap Λ[ℓ]
          (L((finiteFourierTargetPoint κ)^*⟦Λ[ℓ]⟧).map
            (nearbySpecialization Λ[ℓ] (ι := endStrictRingHom κ)
              (𝟙 (Spec (.of (endRing κ))))
              (L((finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧).obj F.obj))))).hom

/-- The concentration of the finite-trait vanishing cycles of a perverse complex in degree `-1`
follows from the injectivity of specialization in degree `-1`. -/
def PerverseFiniteTraitVanishingDegreeReductionStatement : Prop :=
  PerverseFiniteTraitSpecializationInjectiveStatement.{u} →
    PerverseFiniteTraitVanishingDegreeStatement.{u}

end Langlands.Henniart.Laumon
