import Langlands.Correspondence.Laumon.LocalFourierKernelBaseChange
import Langlands.Correspondence.Laumon.CondensedDerivedPullbackComparisons

/-!
# Pullback of extension-by-zero kernels along a base change

A local Fourier kernel is a composite `D(i_!) ⋙ L(a^*) ⋙ (- ⊗ L(q^*) W) ⋙ D(j_!)`: extend
by zero along an open immersion `i`, pull back along `a : U → T`, tensor on the open `U` with the
pullback of a kernel `W` on a plane along coordinates `q : U → P`, and extend by zero along the
open immersion `j : U → X`. For a base change `π : X₁ → X` with `U₁ = U ×_X X₁`, coordinates
`q₁ : U₁ → P₁` over `q` through a map of planes `b : P₁ → P` and an identification
`L(b^*) W ≅ W₁`, its pullback along `π` is the kernel construction on `X₁` built from `a₁`, `q₁`
and `W₁`.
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

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The pullback along a base change `π : X₁ → X` of the kernel construction
`D(i_!) ⋙ L(a^*) ⋙ (- ⊗ L(q^*) W) ⋙ D(j_!)` is the kernel construction
`D(i_!) ⋙ L(a₁^*) ⋙ (- ⊗ L(q₁^*) W₁) ⋙ D(j₁_!)`, for the cartesian square
`U₁ = U ×_X X₁`, a factorization `g ≫ a = a₁`, coordinates `q₁` over `q` through `b` and an
identification `L(b^*) W ≅ W₁`. -/
def extensionKernelPullbackIso {S T U X U₁ X₁ P P₁ : Scheme.{u}} (i : S ⟶ T)
    [IsOpenImmersion i] (a : U ⟶ T) (j : U ⟶ X) [IsOpenImmersion j] (π : X₁ ⟶ X)
    (g : U₁ ⟶ U) (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁] (sq : IsPullback g j₁ j π)
    (a₁ : U₁ ⟶ T) (ha : g ≫ a = a₁) (q : U ⟶ P) (q₁ : U₁ ⟶ P₁) (b : P₁ ⟶ P)
    (hq : q₁ ≫ b = g ≫ q)
    (W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology P) Ab.{u + 1})
      (condensedRingObj Λ P)))
    (W₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology P₁) Ab.{u + 1})
      (condensedRingObj Λ P₁)))
    (eW : L((b)^*⟦Λ⟧).obj W ≅ W₁) :
    (D((i)_!open⟦Λ⟧) ⋙ L((a)^*⟦Λ⟧) ⋙ tensorRight (L((q)^*⟦Λ⟧).obj W) ⋙
        D((j)_!open⟦Λ⟧)) ⋙ L((π)^*⟦Λ⟧) ≅
      D((i)_!open⟦Λ⟧) ⋙ L((a₁)^*⟦Λ⟧) ⋙ tensorRight (L((q₁)^*⟦Λ⟧).obj W₁) ⋙
        D((j₁)_!open⟦Λ⟧) :=
  kernelPullbackIso _ _ _ _ _ _ _ _ _ (derivedOpenExtensionPullbackIso Λ sq)
    (leftDerivedUpperStarCompOfEq Λ ha).symm
    ((leftDerivedUpperStarComp Λ g q).symm.app W ≪≫
      (leftDerivedUpperStarCompOfEq Λ hq).app W ≪≫ L((q₁)^*⟦Λ⟧).mapIso eW)

/-- The underlying complex of the bounded constructible pullback is the derived pullback of the
underlying complex. -/
theorem schemeUpperStar_obj_obj {X Y : Scheme.{u}} (g : X ⟶ Y) (W : Dᵇc(Y)⟦Λ⟧) :
    L((g)^*⟦Λ⟧).obj W.obj = ((schemeUpperStar ℓ g).obj W).obj :=
  rfl

end Langlands.Henniart.Laumon
