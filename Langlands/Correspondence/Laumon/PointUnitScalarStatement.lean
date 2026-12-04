import Langlands.Correspondence.Laumon.FourierFiniteCycles

/-!
# Endomorphisms of the unit at a point act on all stalk cohomology

On a point `P = Spec F`, an endomorphism `s` of the unit `𝟙` of the derived category of module
objects over the condensed coefficient ring `Λ` acts on every complex `C` by the right-unit
conjugate `C ≅ C ⊗ 𝟙 ⟶ C ⊗ 𝟙 ≅ C` of `C ◁ s`. This module states that if `s` multiplies the
degree-zero stalk cohomology of `𝟙` by a constant scalar `c ∈ Γ Λ`, then the endomorphism of `C`
it induces multiplies every stalk cohomology module of `C` by `c`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **Endomorphisms of the unit act on all stalk cohomology by their degree-zero scalar.** For
every commutative condensed ring `Λ`, every commutative ring `F` and every endomorphism `s` of the
unit of the derived category of `Λ`-module objects on `Spec F`: if `s` multiplies the degree-zero
stalk cohomology `H⁰` of the unit by a constant scalar `c ∈ Γ Λ`, then for every complex `C` on
`Spec F` and every degree `n` the endomorphism `C ≅ C ⊗ 𝟙 ⟶ C ⊗ 𝟙 ≅ C` induced by `s` multiplies
the `n`-th stalk cohomology of `C` by `c`. -/
def PointUnitScalarStatement : Prop :=
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (F : Type u) [CommRing F]
    (s : 𝟙_ (DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of F))))) ⟶ 𝟙_ _)
    (c : MonObj.Γ Λ),
    (∀ v, ((DerivedCategory.homologyFunctor _ 0).map (pointComplexMap Λ s)).hom v = c • v) →
    ∀ (C : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
        (condensedRingObj Λ (Spec (.of F))))) (n : ℤ) v,
      ((DerivedCategory.homologyFunctor _ n).map
        (pointComplexMap Λ ((ρ_ C).inv ≫ C ◁ s ≫ (ρ_ C).hom))).hom v = c • v

end Langlands.Henniart.Laumon
