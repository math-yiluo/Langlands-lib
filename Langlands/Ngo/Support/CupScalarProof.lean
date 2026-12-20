import Langlands.Ngo.Support.CupScalar
import Langlands.Ngo.Support.ProperCupProof
import Langlands.CategoryTheory.ShiftedEndUnitProof

/-! # Coefficients and the proper comparison -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive ProperCup.properPoint

namespace CupScalar

open ProperCup

lemma down_precomp {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    {A : C} {B : D} (F : C ⥤ D) [F.CommShift ℤ] (e : F.obj A ≅ B)
    (s : End A) (i : ℤ) (x : ShiftedHom B B i) :
    (F.commShiftIso (-i)).hom.app A ≫ e.hom⟦-i⟧' ≫
        down (i := i) ((e.inv ≫ F.map s.asHom ≫ e.hom) ≫ x) =
      F.map (s.asHom⟦-i⟧') ≫ (F.commShiftIso (-i)).hom.app A ≫ e.hom⟦-i⟧' ≫ down x := by
  rw [Functor.commShiftIso_hom_naturality_assoc, down, down, ← Functor.map_comp_assoc,
    Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp, Category.assoc,
    Functor.map_comp, Category.assoc]

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local notation "U" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ

/-- Scalar endomorphism of the unit obtained by monoidal pullback from the point. -/
def unitScalar (c : PadicAlgCl ℓ) : End (𝟙_ (Db ℓ X.left)) :=
  let F := U (toPoint X)
  let e := (Functor.Monoidal.εIso F).symm
  .of (e.inv ≫ F.map (padicAlgClUnitEndRingHom ℓ (point K) c).asHom ≫ e.hom)

lemma scalar_eq (c : PadicAlgCl ℓ) :
    cupScalar ℓ X c = ShiftedEnd.degreeZero _ (unitScalar ℓ X c) :=
  ShiftedEnd.map_degreeZero (U (toPoint X)) (Functor.Monoidal.εIso _).symm
    (padicAlgClUnitEndRingHom ℓ (point K) c)

lemma central (c : PadicAlgCl ℓ) (x : cupRing ℓ X) : Commute (cupScalar ℓ X c) x := by
  rw [scalar_eq]
  let := commShiftTensorLeftFamily (Profinite.padicAlgClRingObj ℓ) X.left
  have : NatTrans.CommShift (leftUnitorNatTrans (Db ℓ X.left)) ℤ :=
    commShift_boundedConstructible_leftUnitorNatTrans (ℓ := ℓ) (X := X)
  have : NatTrans.CommShift ((curriedTensor (Db ℓ X.left)).map (unitScalar ℓ X c).asHom) ℤ :=
    commShift_boundedConstructible_curriedTensor_map (ℓ := ℓ) (X := X) (unitScalar ℓ X c).asHom
  exact ShiftedEnd.degreeZero_commute (unitScalar ℓ X c) x

variable {X} {Y : Over (Spec (.of K))}
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

lemma pullback (c : PadicAlgCl ℓ) (h : Y ⟶ X) :
    cupPullback ℓ h (cupScalar ℓ X c) = cupScalar ℓ Y c := by
  change ((cupPullback ℓ h).comp (cupPullback ℓ (toPoint X)))
    (ShiftedEnd.degreeZero _ (padicAlgClUnitEndRingHom ℓ (point K) c)) = _
  rw [← cupPullback_comp, comp_toPoint]
  rfl

variable (P : Over (Spec (.of K))) [IsProper P.hom]

lemma pullClass_smul (c : PadicAlgCl ℓ) (i : ℤ) (x : cupGroup ℓ P i) :
    pullClass ℓ (toPoint P) i ((unitScalar ℓ P c).asHom ≫ x) =
      (U (toPoint P)).map ((padicAlgClUnitEndRingHom ℓ (point K) c).asHom⟦-i⟧') ≫
        pullClass ℓ (toPoint P) i x :=
  down_precomp (U (toPoint P)) (Functor.Monoidal.εIso _).symm
    (padicAlgClUnitEndRingHom ℓ (point K) c) i x

lemma adjClass_smul (c : PadicAlgCl ℓ) (i : ℤ) (x : cupGroup ℓ P i) :
    adjClass ℓ (toPoint P) i ((unitScalar ℓ P c).asHom ≫ x) =
      (padicAlgClUnitEndRingHom ℓ (point K) c).asHom⟦-i⟧' ≫ adjClass ℓ (toPoint P) i x := by
  rw [adjClass, pullClass_smul, Adjunction.homEquiv_naturality_left]
  rfl

lemma equiv_smul (c : PadicAlgCl ℓ) (i : ℤ) (x : cupGroup ℓ P i) :
    properCupEquiv ℓ P i ((unitScalar ℓ P c).asHom ≫ x) = c • properCupEquiv ℓ P i x := by
  change gradedHomHom ℓ K (properCupEquiv ℓ P i ((unitScalar ℓ P c).asHom ≫ x)) =
    gradedHomHom ℓ K (c • properCupEquiv ℓ P i x)
  refine Eq.trans ?_ (gradedHomHom_smul ℓ K (-i) (compactUnit ℓ P).obj c
    (properCupEquiv ℓ P i x)).symm
  rw [ProperCup.compare, ProperCup.compare, adjClass_smul]
  exact ((ProEtale.boundedConstructible (coeff ℓ (point K).left)).ι.commShiftIso_inv_naturality_assoc
    (padicAlgClUnitEndRingHom ℓ (point K) c).asHom (-i)
    (adjClass ℓ (toPoint P) i x).hom).symm

lemma incl_smul (c : PadicAlgCl ℓ) (i : ℤ) (x : compactGroup ℓ P i) :
    compactIncl ℓ P i (c • x) = cupScalar ℓ P c * compactIncl ℓ P i x := by
  rw [(central ℓ P c _).eq, scalar_eq]
  unfold compactIncl
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ShiftedEnd.incl_mul_degreeZero]
  congr 1
  apply (properCupEquiv ℓ P i).injective
  rw [equiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end CupScalar

theorem cupScalar_properties : CupScalarStatement.{u} := by
  intro ℓ _ K _ _ _ c
  constructor
  · intro X _ _ _
    exact ⟨CupScalar.central ℓ X c, fun _ _ _ _ h => CupScalar.pullback ℓ c h⟩
  · intro P _ i x
    exact CupScalar.incl_smul ℓ P c i x

end Langlands.Ngo.Support
