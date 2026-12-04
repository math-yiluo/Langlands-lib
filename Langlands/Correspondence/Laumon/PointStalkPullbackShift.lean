import Langlands.Correspondence.Laumon.LocalFourierComparison

/-!
# Point stalk cohomology along isomorphisms, maps of special fibres and shifts

Isomorphic complexes have isomorphic stalk cohomology. The stalk cohomology of a pulled-back complex at a point is the stalk cohomology of the complex
at the image point, and the stalk cohomology of a shifted complex is the stalk cohomology of the
complex in the shifted degree.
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

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}

/-- An isomorphism of complexes on the strict special fibre induces an isomorphism of their stalk
cohomology at every point and in every degree. -/
def pointStalkCohomologyMapIso {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    {C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))} (e : C ≅ C')
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ) :
    pointStalkCohomology Λ f C x n ≅ pointStalkCohomology Λ f C' x n :=
  (DerivedCategory.homologyFunctor _ n).mapIso
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.mapIso
      (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).mapIso (L((x)^*⟦Λ⟧).mapIso e)))

/-- The stalk cohomology at `x` of the pullback `Lm^* C` along a map `m` of strict special fibres
is the stalk cohomology of `C` at the image `y = x ≫ m`. -/
def pointStalkCohomologyPullbackIso {X₁ X₂ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (.of A))
    (f₂ : X₂ ⟶ Spec (.of A)) (m : strictChartSpecial ι f₁ ⟶ strictChartSpecial ι f₂)
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f₂)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f₂))))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f₁)
    (y : Spec (.of F) ⟶ strictChartSpecial ι f₂) (h : x ≫ m = y) (n : ℤ) :
    pointStalkCohomology Λ f₁ (L((m)^*⟦Λ⟧).obj C) x n ≅ pointStalkCohomology Λ f₂ C y n :=
  (DerivedCategory.homologyFunctor _ n).mapIso
    ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.mapIso
      (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).mapIso ((leftDerivedUpperStarCompOfEq Λ h).app C).symm))

/-- The stalk cohomology in degree `n` of `D[a]` is the stalk cohomology of `D` in degree
`a + n`. -/
def pointStalkCohomologyShiftIso {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (D : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) (a n n' : ℤ)
    (h : a + n = n') :
    pointStalkCohomology Λ f (D⟦a⟧) x n ≅ pointStalkCohomology Λ f D x n' :=
  (DerivedCategory.homologyFunctor _ n).mapIso (pointStalkShiftIso Λ f D x a) ≪≫
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) 0).shiftIso a n n' h).app
      (pointStalkComplex Λ f D x)

end Langlands.Henniart.Laumon
