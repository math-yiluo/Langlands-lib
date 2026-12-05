import Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement
import Langlands.Correspondence.Laumon.FourierTraitRestriction
import Langlands.Correspondence.Laumon.GeometricPointCoefficientSections

/-!
# Sections of `𝓗⁻¹` of a perverse complex over the strict trait at a finite point

Let `F` be a bounded constructible `ℚ̄_ℓ`-complex on the affine line `A` whose Weil realization is
perverse, and let `G = 𝓗⁻¹F` be its cohomology sheaf in degree `-1`. Pull `G` back to the strict
henselization `Spec R` of `A` at a finite point. Restricting sections from `Spec R` to its
geometric generic point `Spec K̄` is injective, because `G` has no nonzero section supported on a
closed point. This injectivity implies the concentration in degree `-1` of the vanishing cycles
of `F` at that point (Laumon 1987, (2.3.2)).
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

/-- For a complex `F` on the affine line with perverse Weil realization, restricting sections of
the pullback of `𝓗⁻¹F` from the strict henselization `Spec (endStrictRing κ)` at the finite point
under `a` to its geometric generic point `Spec (endGenericClosure κ)` is injective. The map is
the coefficient sections on `Spec (endStrictRing κ)` of the unit of the adjunction for
`fourierStrictGenericPoint κ`, at the pullback of `𝓗⁻¹F` along `Spec (endStrictRing κ) ⟶
Spec (endRing κ) ⟶ A`. -/
def PerverseStrictTraitSectionsInjectiveStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (κ : Type u) [Field κ] [Algebra k κ] [Finite κ] (a : κ)
    (F : Dᵇc((fourierLine k).left)⟦Λ[ℓ]⟧),
    (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj F)) →
    Function.Injective
      ((condensedRingCoefficientSections Λ[ℓ] (Spec (.of (endStrictRing κ)))).map
        ((upperStarLowerStarAdjunction Λ[ℓ] (fourierStrictGenericPoint κ)).unit.app
          ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
              finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj
            ((DerivedCategory.homologyFunctor _ (-1)).obj F.obj)))).hom

/-- The concentration of the finite-trait vanishing cycles of a perverse complex in degree `-1`
follows from the injectivity of the restriction of sections of `𝓗⁻¹` from the strict trait to
its geometric generic point. -/
def PerverseFiniteTraitVanishingDegreeSectionsReductionStatement : Prop :=
  PerverseStrictTraitSectionsInjectiveStatement.{u} →
    PerverseFiniteTraitVanishingDegreeStatement.{u}

end Langlands.Henniart.Laumon
