import Langlands.Ngo.Support.StrictLocalSections
import Langlands.Ngo.Support.RelativeCap
import WeilConjectures.CategoryTheory.Monoidal.SubcategoryShiftNatTrans
import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.Shift

/-! # Cap operators of closed stalk classes -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.Functor

universe u

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory

/-- The tensor product restricts to constructible complexes also on the
local base, using only Noetherianity of the underlying space. -/
local instance localCapMonoidal (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X] :
    (boundedConstructible (coeff ℓ X)).IsMonoidal where
  prop_unit := boundedConstructible_tensorUnit _ X
  prop_tensor _ _ hK hL := boundedConstructible_tensorObj
    (tensorHypotheses_padicAlgClRingObj ℓ).lisseTensorHypotheses hK hL

section

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]

/-- The complex with the regular module in degree minus one is the image
of the tensor unit shifted by one under the full inclusion. -/
def capSourceIso :
    (DerivedCategory.singleFunctor (Modules ℓ X) (-1)).obj (Mod.regular (coeff ℓ X)) ≅
      ((𝟙_ (Db ℓ X)) ⟦(1 : ℤ)⟧).obj :=
  let I := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  (((DerivedCategory.singleFunctors (Modules ℓ X)).shiftIso 1 (-1) 0 (by decide)).symm.app
    (𝟙_ (Modules ℓ X))) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (DerivedCategory.singleFunctorObjUnitIso (Modules ℓ X)) ≪≫
    (I.commShiftIso (1 : ℤ)).symm.app (𝟙_ (Db ℓ X))

/-- Evaluate a shifted unit morphism as an ordinary degree minus one class. -/
def capClassValue (x : X) (H : Db ℓ X) (a : (𝟙_ (Db ℓ X)) ⟦(1 : ℤ)⟧ ⟶ H) :
    (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) :=
  sectionValue ℓ X x (-1) H.obj ((capSourceIso ℓ X).hom ≫ a.hom)

end

/-- Restrict the usual shift constraint of the derived tensor product. -/
local instance localCapShift (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X] (A : Db ℓ X) :
    ((curriedTensor (Db ℓ X)).flip.obj A).CommShift ℤ := by
  have h := ProEtale.isCommMonObj_condensedRingObj (Profinite.padicAlgClRingObj ℓ) X
  let : MonoidalClosed (Modules ℓ X) :=
    @CategoryTheory.Mod.monoidalClosed _ _ _ _ _ _ _ _ _ h
  let : SymmetricCategory (Modules ℓ X) :=
    @CategoryTheory.Mod.symmetricCategory _ _ _ _ _ _ _ _ _ h
  let : Abelian.HasFunctorialFlatResolution (Modules ℓ X) :=
    @CategoryTheory.Mod.hasFunctorialFlatResolution _ _ _ _ _ _ _ _ _ h inferInstance
  refine @ObjectProperty.commShiftTensorRight _ _ _ (boundedConstructible (coeff ℓ X)) _ ℤ _ _ _ A ?_
  exact DerivedCategory.commShiftTensorRight (Modules ℓ X) A.obj

/-- Act on the first factor by the lifted class and transpose the result
from a shifted source to a shifted target. -/
def capGenerator (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {H A : Db ℓ X} (c : H ⊗ A ⟶ A) (a : (𝟙_ (Db ℓ X)) ⟦(1 : ℤ)⟧ ⟶ H) :
    A ⟶ A⟦(-1 : ℤ)⟧ :=
  (shiftEquiv (Db ℓ X) (1 : ℤ)).toAdjunction.homEquiv A A
    ((λ_ A).inv⟦(1 : ℤ)⟧' ≫
      (((curriedTensor (Db ℓ X)).flip.obj A).commShiftIso (1 : ℤ)).inv.app (𝟙_ _) ≫
      a ▷ A ≫ c)

/-- Each closed degree minus one class gives a unique shifted unit map.
Its values specialize by transport of germs. Its operator intertwines all
maps respecting the original action. -/
def StrictLocalCapStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))],
    let X := Spec (.of R)
    let t := closedPoint R
    ∀ H : Db ℓ X,
      Function.Bijective (capClassValue ℓ X t H) ∧
      (∀ (s : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
        (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
        ∀ a, α.app ((ordinary ℓ X (-1)).obj H) (capClassValue ℓ X t H a) =
          capClassValue ℓ X s H a) ∧
      ∀ (A B : Db ℓ X) (c : H ⊗ A ⟶ A) (d : H ⊗ B ⟶ B) (b : A ⟶ B),
        c ≫ b = H ◁ b ≫ d → ∀ a,
          b ≫ capGenerator ℓ d a = capGenerator ℓ c a ≫ b⟦(-1 : ℤ)⟧'

end Langlands.Ngo.Support
