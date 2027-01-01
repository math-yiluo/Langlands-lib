import Langlands.Geometry.Perverse.ImmersionSupport
import Langlands.Correspondence.Laumon.ArithmeticFourierKernelDualizable
import Langlands.Correspondence.Laumon.FourierKernelWeilComparison
import Langlands.Correspondence.Laumon.WeilRealizationTensor
import Langlands.Correspondence.Laumon.NativeCondensedWeilTensorCanonical
import WeilConjectures.CategoryTheory.Monoidal.Rigid.Flat

/-! # Realization of the Fourier kernel twist along an arbitrary map to the plane -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

private def pullComparison {U Y : Scheme.{u}} [U.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (z : U ⟶ Y) [z.IsOver (Spec (.of k))]
    {B : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    {L : WeilSheaf k ℓ Y}
    (e : (geometricFiberWeilLowerStar Λ (Y ↘ Spec (.of k))).obj B ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ Y).obj L.obj) :
    (geometricFiberWeilLowerStar Λ (U ↘ Spec (.of k))).obj
      ((CondensedRing.upperStar Λ z).obj B) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ U).obj ((WeilSheaf.upperStar z).obj
        L).obj :=
    (upperStarCompGeometricFiberWeilLowerStarIso
      (upperStarWeilCompatible Λ z (comp_over z _))).app B ≪≫
    (geometricFiberMapWeilUpperStar Λ z (comp_over z _)).mapIso e ≪≫
    (ProEtaleWeilSheaf.upperStarCompToCondensedIso k ℓ z).symm.app L.obj

variable {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1400000 in
private def tensorComparison
    (B : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1}) (condensedRingObj Λ X.left))
    (hB : ObjectProperty.flat B)
    (K : Db ℓ X.left) (eK : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj B)
    (L : WeilSheaf k ℓ X.left) (hL : L.IsLisse)
    (e : (geometricFiberWeilLowerStar Λ (X.left ↘ Spec (.of k))).obj B ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ X.left).obj L.obj) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    tensorRight K ⋙ weilRealization k ℓ X ≅ weilRealization k ℓ X ⋙
      WeilComplex.tensorLisse L hL := by
  let fibre := geometricFiberWeilLowerStar Λ (X.left ↘ Spec (.of k))
  let Fr := CondensedRing.lowerStar Λ (X.left ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv
  letI := geometricGaloisFrobeniusLowerStarMonoidal Λ (X.left ↘ Spec (.of k))
  exact weilRealizationLisseTensorIsoOfSheafComparison (X := X) B hB K eK L hL
    (tensorRightCompGeometricFiberWeilLowerStarIso Λ (X.left ↘ Spec (.of k)) B ≪≫
      Functor.isoWhiskerLeft fibre (Endofunctor.IsoAlgebra.tensorWithIsoOfIso Fr e))
    (ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso k ℓ X.left L.obj)

set_option maxHeartbeats 1400000 in
private def pullSingleIso {U Y : Scheme.{u}} (z : U ⟶ Y)
    (B : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (K : Db ℓ Y) (eK : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj B) :
    ((pull ℓ z).obj K).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj ((CondensedRing.upperStar Λ z).obj B) :=
  (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory Λ z).app K.obj ≪≫
    (CondensedRing.upperStar Λ z).mapDerivedCategory.mapIso eK ≪≫
    ((CondensedRing.upperStar Λ z).mapDerivedCategorySingleFunctor 0).app B

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1400000 in
private def pullTensorRealization {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (z : X.left ⟶ Y) [z.IsOver (Spec (.of k))]
    (B : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (hB : ObjectProperty.flat ((CondensedRing.upperStar Λ z).obj B))
    (K : Db ℓ Y) (eK : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj B)
    (L : WeilSheaf k ℓ Y) (hL : L.IsLisse)
    (e : (geometricFiberWeilLowerStar Λ (Y ↘ Spec (.of k))).obj B ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ Y).obj L.obj) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    tensorRight ((pull ℓ z).obj K) ⋙ weilRealization k ℓ X ≅ weilRealization k ℓ X ⋙
      WeilComplex.tensorLisse ((WeilSheaf.upperStar z).obj L) (hL.upperStar z) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  exact tensorComparison (X := X) _ hB ((pull ℓ z).obj K) (pullSingleIso z B K eK)
    ((WeilSheaf.upperStar z).obj L) (hL.upperStar z)
    (pullComparison z (L := L) e)

omit [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- Pull back the arithmetic Artin–Schreier kernel of the product pairing. -/
def phase (z : X.left ⟶ affinePlane k) : Db ℓ X.left :=
  (pull ℓ z).obj (arithmeticFourierKernel k ℓ ψ)

private def Compared {T : Scheme.{u}} (a : T ⟶ Spec (.of k))
    (B : Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))
    (L : @ProEtaleWeilSheaf k _ _ ℓ _ T ⟨a⟩) : Prop :=
  letI : T.Over (Spec (.of k)) := ⟨a⟩
  Nonempty ((geometricFiberWeilLowerStar Λ a).obj B ≅ (ProEtaleWeilSheaf.toCondensed k ℓ T).obj L)

omit [Fact (ringChar k ≠ ℓ)] in
private lemma compared_iff {T : Scheme.{u}} (a : T ⟶ Spec (.of k))
    (B : Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))
    (L : @ProEtaleWeilSheaf k _ _ ℓ _ T ⟨a⟩) :
    letI : T.Over (Spec (.of k)) := ⟨a⟩
    Compared a B L ↔ Nonempty ((geometricFiberWeilLowerStar Λ a).obj B ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ T).obj L) := Iff.rfl

private lemma phaseCompared :
    Compared (affinePlane k ↘ Spec (.of k)) (arithmeticFourierKernelSheaf ψ)
      (fourierKernel ψ).obj :=
  (compared_iff (fourierPlane k).hom (arithmeticFourierKernelSheaf ψ) (fourierKernel ψ).obj).mpr
    (arithmeticFourierKernelWeilComparison ψ)

private lemma planeComparison :
    Nonempty ((geometricFiberWeilLowerStar Λ (affinePlane k ↘ Spec (.of k))).obj
      (arithmeticFourierKernelSheaf ψ) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (affinePlane k)).obj (fourierKernel ψ).obj) :=
  (compared_iff (affinePlane k ↘ Spec (.of k)) (arithmeticFourierKernelSheaf ψ)
    (fourierKernel ψ).obj).mp (phaseCompared ψ)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- Realization intertwines arithmetic tensor by the phase and native
tensor by the corresponding lisse Weil sheaf. -/
def phaseRealization (z : X.left ⟶ affinePlane k) [z.IsOver (Spec (.of k))] :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    let R := weilRealization k ℓ X
    tensorRight (phase (X := X) ψ z) ⋙ R ≅ R ⋙
      WeilComplex.tensorLisse ((WeilSheaf.upperStar z).obj (fourierKernel ψ))
        ((isLisse_fourierKernel ψ).upperStar z) := by
  intro R
  have hB : ObjectProperty.flat ((CondensedRing.upperStar Λ z).obj (arithmeticFourierKernelSheaf ψ)) :=
    ((isDualizable_arithmeticFourierKernelSheaf ψ).map (CondensedRing.upperStar Λ z)).flat
  exact pullTensorRealization (X := X) z (arithmeticFourierKernelSheaf ψ) hB
    (arithmeticFourierKernel k ℓ ψ) (Iso.refl _) (fourierKernel ψ)
    (isLisse_fourierKernel ψ) (planeComparison ψ).some

end Langlands.Geometry.Perverse.WeightAmplification
