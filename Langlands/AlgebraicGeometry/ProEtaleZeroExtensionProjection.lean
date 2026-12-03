import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection
import WeilConjectures.SixFunctors.NearbyCycles.HomComp

/-!
# Extension by zero, pullback and the projection formula

For an open immersion `a : U → Z` the unit `M ⟶ La^* D(a_!) M` of the adjunction
`D(a_!) ⊣ La^*` is an isomorphism, so the derived pullback of `D(a_!) M` along any morphism
`g` that factors as `r ≫ a` is `Lr^* M`. Combined with the derived projection formula
`D(j_!)(T ⊗ Lj^* N) ≅ D(j_!) T ⊗ N` for an open immersion `j`, this rewrites the extension by zero
of a tensor product `T ⊗ Lp^* M` along open immersions `j₁`, `j₂` as a tensor product
`D(j₂_!)(D(j₁_!) T) ⊗ Lq^*(D(a_!) M)`, whenever `j₁ ≫ j₂ ≫ q = p ≫ a`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.ProEtale

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The unit `M ≅ La^* D(a_!) M` of the adjunction `D(a_!) ⊣ La^*` along an open immersion `a`,
an isomorphism. -/
def openImmersionUnitIso {U Z : Scheme.{u}} (a : U ⟶ Z) [IsOpenImmersion a]
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))) :
    M ≅ L((a)^*⟦Λ⟧).obj ((D((a)_!open⟦Λ⟧)).obj M) :=
  asIso ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ a).unit.app M)

/-- The derived projection formula `D(j_!)(M ⊗ Lj^* N) ≅ D(j_!) M ⊗ N` along an open immersion
`j`, from weil-conjectures' `ProEtale.CondensedRing.openImmersionProjectionComparison'`. -/
def openImmersionProjectionIso {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U)))
    (N : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (D((j)_!open⟦Λ⟧)).obj (M ⊗ L((j)^*⟦Λ⟧).obj N) ≅ (D((j)_!open⟦Λ⟧)).obj M ⊗ N :=
  asIso (((openImmersionProjectionComparison' Λ j).app M).app N)

/-- **Pullback of an extension by zero along a map into the open**: for an open immersion
`a : U → Z` and a morphism `g : Y → Z` with `g = r ≫ a`, `Lg^* D(a_!) M ≅ Lr^* M`. -/
def leftDerivedUpperStarLowerShriekIsoOfEq {U Y Z : Scheme.{u}} {a : U ⟶ Z} [IsOpenImmersion a]
    {g : Y ⟶ Z} {r : Y ⟶ U} (h : r ≫ a = g)
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))) :
    L((g)^*⟦Λ⟧).obj ((D((a)_!open⟦Λ⟧)).obj M) ≅ L((r)^*⟦Λ⟧).obj M :=
  (leftDerivedUpperStarCompOfEq Λ h).app _ ≪≫ L((r)^*⟦Λ⟧).mapIso (openImmersionUnitIso Λ a M).symm

/-- **The projection formula along a factorization**: for open immersions `j : W → Y` and
`a : U → Z` and morphisms `p : W → U`, `q : Y → Z` with `j ≫ q = p ≫ a`,
`D(j_!)(T ⊗ Lp^* M) ≅ D(j_!) T ⊗ Lq^*(D(a_!) M)`. -/
def openImmersionLowerShriekTensorIso {W U Y Z : Scheme.{u}} {j : W ⟶ Y} [IsOpenImmersion j]
    {q : Y ⟶ Z} {p : W ⟶ U} {a : U ⟶ Z} [IsOpenImmersion a] (h : j ≫ q = p ≫ a)
    (T : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1})
      (condensedRingObj Λ W)))
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))) :
    (D((j)_!open⟦Λ⟧)).obj (T ⊗ L((p)^*⟦Λ⟧).obj M) ≅
      (D((j)_!open⟦Λ⟧)).obj T ⊗ L((q)^*⟦Λ⟧).obj ((D((a)_!open⟦Λ⟧)).obj M) :=
  (D((j)_!open⟦Λ⟧)).mapIso (whiskerLeftIso T
    ((leftDerivedUpperStarLowerShriekIsoOfEq Λ h.symm M).symm ≪≫
      (leftDerivedUpperStarComp Λ j q).app _)) ≪≫
    openImmersionProjectionIso Λ j T _

/-- **The projection formula along a factorization through two open immersions**: for open
immersions `j₁ : W → V`, `j₂ : V → Y`, `a : U → Z` and morphisms `p : W → U`, `q : Y → Z` with
`j₁ ≫ j₂ ≫ q = p ≫ a`,
`D(j₂_!)(D(j₁_!)(T ⊗ Lp^* M)) ≅ D(j₂_!)(D(j₁_!) T) ⊗ Lq^*(D(a_!) M)`. -/
def openImmersionLowerShriekTwoTensorIso {W V U Y Z : Scheme.{u}} {j₁ : W ⟶ V}
    [IsOpenImmersion j₁] {j₂ : V ⟶ Y} [IsOpenImmersion j₂] {q : Y ⟶ Z} {p : W ⟶ U}
    {a : U ⟶ Z} [IsOpenImmersion a] (h : j₁ ≫ j₂ ≫ q = p ≫ a)
    (T : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1})
      (condensedRingObj Λ W)))
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U))) :
    (D((j₂)_!open⟦Λ⟧)).obj ((D((j₁)_!open⟦Λ⟧)).obj (T ⊗ L((p)^*⟦Λ⟧).obj M)) ≅
      (D((j₂)_!open⟦Λ⟧)).obj ((D((j₁)_!open⟦Λ⟧)).obj T) ⊗
        L((q)^*⟦Λ⟧).obj ((D((a)_!open⟦Λ⟧)).obj M) :=
  (D((j₂)_!open⟦Λ⟧)).mapIso (openImmersionLowerShriekTensorIso Λ h T M ≪≫
    whiskerLeftIso _ ((leftDerivedUpperStarComp Λ j₂ q).app _)) ≪≫
    openImmersionProjectionIso Λ j₂ _ _

/-- **Two factorizations of an open immersion**: for open immersions with
`j₁ ≫ j₂ = J ≫ c`, `D(j₁_!) ⋙ D(j₂_!) ≅ D(J_!) ⋙ D(c_!)`. Both functors are left adjoint to the
derived pullback along the common composite, by uniqueness of left adjoints. -/
def openImmersionLowerShriekCompIsoOfEq {W V U Y : Scheme.{u}} {j₁ : W ⟶ V}
    [IsOpenImmersion j₁] {j₂ : V ⟶ Y} [IsOpenImmersion j₂] {J : W ⟶ U} [IsOpenImmersion J]
    {c : U ⟶ Y} [IsOpenImmersion c] (h : j₁ ≫ j₂ = J ≫ c) :
    D((j₁)_!open⟦Λ⟧) ⋙ D((j₂)_!open⟦Λ⟧) ≅ D((J)_!open⟦Λ⟧) ⋙ D((c)_!open⟦Λ⟧) :=
  ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j₁).comp
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j₂)).leftAdjointUniq
    (((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ J).comp
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ c)).ofNatIsoRight
      ((leftDerivedUpperStarComp Λ J c).symm ≪≫ leftDerivedUpperStarCompOfEq Λ h))

/-- **Restriction of a two-step extension by zero to an open through which it factors**: for
open immersions with `j₁ ≫ j₂ = J ≫ c`, `Lc^*(D(j₂_!)(D(j₁_!) T)) ≅ D(J_!) T`. -/
def leftDerivedUpperStarOpenImmersionLowerShriekTwoIso {W V U Y : Scheme.{u}} {j₁ : W ⟶ V}
    [IsOpenImmersion j₁] {j₂ : V ⟶ Y} [IsOpenImmersion j₂] {J : W ⟶ U} [IsOpenImmersion J]
    {c : U ⟶ Y} [IsOpenImmersion c] (h : j₁ ≫ j₂ = J ≫ c)
    (T : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1})
      (condensedRingObj Λ W))) :
    L((c)^*⟦Λ⟧).obj ((D((j₂)_!open⟦Λ⟧)).obj ((D((j₁)_!open⟦Λ⟧)).obj T)) ≅
      (D((J)_!open⟦Λ⟧)).obj T :=
  L((c)^*⟦Λ⟧).mapIso ((openImmersionLowerShriekCompIsoOfEq Λ h).app T) ≪≫
    (openImmersionUnitIso Λ c _).symm

end Langlands.ProEtale
