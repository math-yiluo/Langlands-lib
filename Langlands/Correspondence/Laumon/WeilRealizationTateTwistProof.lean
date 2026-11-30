import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilRealizationLifting
import Langlands.Correspondence.Laumon.ArithmeticTateTensorInverse
import Langlands.Correspondence.Laumon.WeilRealizationTensor
import Langlands.Correspondence.Laumon.NativeCondensedWeilTensorCanonical
import WeilConjectures.WeilSheaf.SmoothPurityNativeTateDescent
import WeilConjectures.WeilSheaf.FourierInversion.TensorLisse

/-! # Compatibility of Weil realization with Tate twists -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Endofunctor
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

private def inverseComparison {C D : Type*} [Category* C] [Category* D]
    {A A' : C ⥤ C} {B B' : D ⥤ D} {R : C ⥤ D}
    (α : A ⋙ R ≅ R ⋙ B) (a : A' ⋙ A ≅ 𝟭 C) (b : B ⋙ B' ≅ 𝟭 D) :
    A' ⋙ R ≅ R ⋙ B' :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ b.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _) _ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ α.symm) _ ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _).symm _ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight a _) _ ≪≫
    Functor.isoWhiskerRight (Functor.leftUnitor _) _


namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "E₁" => ProEtaleWeilSheaf.toCondensed k ℓ X.left
local notation "R" => weilRealization k ℓ X

section CondensedComparison

local instance : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
local notation "a" => (X.left ↘ Spec (CommRingCat.of k))
local notation "D₁" => geometricFiberWeilLowerStar Λ a
local notation "Q" =>
  CondensedRing.lowerStar Λ (Iso.inv (Aut.asIso (Scheme.Hom.geometricGaloisFrobenius a)))
local instance : (Q).Monoidal := geometricGaloisFrobeniusLowerStarMonoidal Λ a

private def coefficientIsoOfDescentIso
    (B : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1}) (condensedRingObj Λ X.left))
    (L : WeilSheaf k ℓ X.left) (α : (E₁).obj L.obj ≅ (D₁).obj B) :
    ProEtaleWeilSheaf.tensorFunctor k ℓ X.left L.obj ⋙ E₁ ≅
      E₁ ⋙ IsoAlgebra.tensorWith Q ((D₁).obj B).str :=
  ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso k ℓ X.left L.obj ≪≫
    Functor.isoWhiskerLeft E₁ (IsoAlgebra.tensorWithIsoOfIso Q α)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private def weilRealizationLisseTensorIso
    (B : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1}) (condensedRingObj Λ X.left))
    (hB : ObjectProperty.flat B) (K : Dᵇc(X.left)⟦Λ⟧)
    (eK : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj B)
    (L : WeilSheaf k ℓ X.left) (hL : L.IsLisse) (α : (E₁).obj L.obj ≅ (D₁).obj B) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    tensorRight K ⋙ R ≅ R ⋙ WeilComplex.tensorLisse L hL :=
  weilRealizationLisseTensorIsoOfSheafComparison B hB K eK L hL
    (tensorRightCompGeometricFiberWeilLowerStarIso Λ a B)
    (coefficientIsoOfDescentIso ℓ X B L α)

omit [Fintype k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] in
private theorem flat_arithmeticTateSheaf (d : ℤ) :
    ObjectProperty.flat (ProEtale.tateTwist X.left ℓ d) :=
  have : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  (isLocallyFree_tateTwist ℓ X.hom d).flat

private def boundedConstructibleTateTwist_zeroObjIso (d : ℤ) :
    (boundedConstructibleTateTwist ℓ X d 0).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj (ProEtale.tateTwist X.left ℓ d) :=
  (shiftFunctorZero _ ℤ).app _

private def weilRealizationTateTwistNatIsoOfDescent (d : ℕ)
    (α : (E₁).obj (WeilSheaf.tateTwistSheaf k ℓ X.left d).obj ≅
      (D₁).obj (ProEtale.tateTwist X.left ℓ d)) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    tensorRight (boundedConstructibleTateTwist ℓ X d 0) ⋙ R ≅
      R ⋙ WeilComplex.tateTwist k ℓ X.left d :=
  weilRealizationLisseTensorIso ℓ X (ProEtale.tateTwist X.left ℓ d)
    (flat_arithmeticTateSheaf ℓ X d) (boundedConstructibleTateTwist ℓ X d 0)
    (boundedConstructibleTateTwist_zeroObjIso ℓ X d) _
    (WeilSheaf.isLisse_tateTwistSheaf k ℓ X.left d) α

private theorem nonempty_weilRealizationTateTwistNatIsoAux (d : ℕ) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    Nonempty (tensorRight (boundedConstructibleTateTwist ℓ X d 0) ⋙ R ≅
      R ⋙ WeilComplex.tateTwist k ℓ X.left d) :=
  (WeilSheaf.purity_nonempty_toCondensedTateDescentIso k ℓ X.left d).map
    (weilRealizationTateTwistNatIsoOfDescent ℓ X d)

end CondensedComparison

/-- Realization commutes with the arithmetic Tate twists in nonnegative degree. -/
private theorem nonempty_weilRealizationTateTwistNatIso (d : ℕ) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    Nonempty (tensorRight (boundedConstructibleTateTwist ℓ X d 0) ⋙ weilRealization k ℓ X ≅
      weilRealization k ℓ X ⋙ WeilComplex.tateTwist k ℓ X.left d) :=
  nonempty_weilRealizationTateTwistNatIsoAux ℓ X d


private def weilRealizationNegativeTateIsoOfPositive (d : ℕ) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    (tensorRight (boundedConstructibleTateTwist ℓ X (Int.ofNat (d + 1)) 0) ⋙ weilRealization k ℓ X ≅
      weilRealization k ℓ X ⋙ WeilComplex.tateTwist k ℓ X.left (Int.ofNat (d + 1))) →
    (tensorRight (boundedConstructibleTateTwist ℓ X (Int.negSucc d) 0) ⋙ weilRealization k ℓ X ≅
      weilRealization k ℓ X ⋙ WeilComplex.tateTwist k ℓ X.left (Int.negSucc d)) := by
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  intro α
  exact inverseComparison α (arithmeticNegativeTateTwistCompPositiveIso ℓ X d)
    (WeilComplex.tateTwistCompTateTwistIso (Int.ofNat (d + 1)) (Int.negSucc d) (by
      change ((d + 1 : ℕ) : ℤ) + Int.negSucc d = 0
      omega))

/-- Weil realization carries arithmetic tensor by every integral Tate line to native Tate twist. -/
theorem weilRealizationTateTwist : WeilRealizationTateTwistStatement.{u} := by
  intro k _ _ l _ _ X _ _ _ d
  cases d with
  | ofNat d => exact nonempty_weilRealizationTateTwistNatIso l X d
  | negSucc d =>
      exact (nonempty_weilRealizationTateTwistNatIso l X (d + 1)).map
        (weilRealizationNegativeTateIsoOfPositive l X d)

end Langlands.Henniart.Laumon
