import Langlands.Correspondence.Laumon.RelativeClassPullback
import Langlands.Correspondence.Laumon.ConstantSupportedClass
import WeilConjectures.SmoothPurity.TateTwistPullback
import WeilConjectures.TraceFormula.DualizingSmooth
import WeilConjectures.TraceFormula.WeilIdentityStructure

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Adjunction

variable {C D : Type*} [Category* C] [Category* D]
  {F : C ⥤ D} {G : D ⥤ C} {P : C ⥤ C} {Q : D ⥤ D}

private theorem exceptionalBaseChange_identity
    (a : F ⊣ G) (p : P ≅ 𝟭 C) (q : Q ≅ 𝟭 D)
    (β : F ⋙ Q ⟶ P ⋙ F) [IsIso β]
    (hβ : ∀ M, β.app M = q.hom.app (F.obj M) ≫ F.map (p.inv.app M)) (N : D) :
    Adjunction.exceptionalBaseChange a a β N =
      p.hom.app (G.obj N) ≫ G.map (q.inv.app N) := by
  have hInv (M : C) :
      inv (β.app M) = F.map (p.hom.app M) ≫ q.inv.app (F.obj M) := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [hβ, Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id_app]
    change q.hom.app (F.obj M) ≫ F.map (𝟙 M) ≫ q.inv.app (F.obj M) = _
    rw [F.map_id]
    exact (congrArg (fun r : F.obj M ⟶ Q.obj (F.obj M) ↦ q.hom.app (F.obj M) ≫ r)
      (Category.id_comp (q.inv.app (F.obj M)))).trans (q.hom_inv_id_app (F.obj M))
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.exceptionalBaseChange, Equiv.symm_apply_apply, hInv,
    Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_counit, Category.assoc]
  have h := q.inv.naturality (a.counit.app N)
  change a.counit.app N ≫ q.inv.app N =
    q.inv.app (F.obj (G.obj N)) ≫ Q.map (a.counit.app N) at h
  rw [← h, Category.assoc]

end Adjunction

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" Z => Dᵇc(Over.left Z)⟦Λ⟧
local notation "L" => boundedConstructibleUpperStar Λ ℓ
local notation "R" => boundedConstructibleUpperShriek ℓ
local notation "ε" g => pullbackUnitIso ℓ g
local notation "Lcomp" => boundedConstructibleUpperStarComp Λ ℓ
local notation "Lid" => boundedConstructibleUpperStarId Λ ℓ

section BaseChange

variable {X Y X' Y' X'' Y'' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  [LocallyOfFiniteType X''.hom] [QuasiCompact X''.hom] [IsSeparated X''.hom]
  [LocallyOfFiniteType Y''.hom] [QuasiCompact Y''.hom] [IsSeparated Y''.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- Exceptional base change of the relative dualizing complex, with the coefficient unit
identified along the base map. -/
def relativeDualizingBaseChange (sq : IsPullback g' f' f g) :
    (L g').obj ((R f).obj (𝟙_ (D Y))) ⟶ (R f').obj (𝟙_ (D Y')) :=
  upperShriekBaseChange ℓ sq (𝟙_ (D Y)) ≫ (R f').map (ε g).inv

set_option maxHeartbeats 600000 in
/-- The normalized exceptional base change along two identity arrows is the identity
comparison for ordinary pullback. -/
theorem relativeDualizingBaseChange_identity (sq : IsPullback (𝟙 X) f f (𝟙 Y)) :
    relativeDualizingBaseChange ℓ sq = (Lid X).hom.app ((R f).obj (𝟙_ (D Y))) := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  have h := exceptionalBaseChange_identity (boundedConstructibleUpperShriekAdjunction ℓ f)
    (Lid X) (Lid Y) (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)
    (boundedConstructibleLowerShriekBaseChange_padicAlgCl_app_of_horizontal_id ℓ sq) (𝟙_ (D Y))
  rw [relativeDualizingBaseChange, upperShriekBaseChange_eq_exceptionalBaseChange, h,
    Category.assoc, ← (R f).map_comp, pullbackUnitIso,
    ← boundedConstructibleUpperStarId_hom_app_unit, Iso.inv_hom_id_app]
  rw [(R f).map_id ((𝟭 (D Y)).obj (𝟙_ (D Y)))]
  exact Category.comp_id _

/-- The horizontal pasting law for the relative dualizing complex, including the
comparison of the coefficient unit. -/
theorem relativeDualizingBaseChange_paste_horiz (sq : IsPullback g' f' f g)
    {h : Y'' ⟶ Y'} {f'' : X'' ⟶ Y''} {h' : X'' ⟶ X'}
    (sq' : IsPullback h' f'' f' h) :
    relativeDualizingBaseChange ℓ (sq'.paste_horiz sq) =
      (Lcomp h' g').hom.app ((R f).obj (𝟙_ (D Y))) ≫
        (L h').map (relativeDualizingBaseChange ℓ sq) ≫ relativeDualizingBaseChange ℓ sq' := by
  have hUnit : (Lcomp h g).inv.app (𝟙_ (D Y)) ≫ (ε (h ≫ g)).inv =
      (L h).map (ε g).inv ≫ (ε h).inv := by
    rw [← cancel_epi ((Lcomp h g).hom.app (𝟙_ (D Y))), Iso.hom_inv_id_app_assoc]
    exact (boundedConstructibleUpperStarComp_hom_app_unit ℓ h g).symm
  have hn := (upperShriekBaseChangeNatTrans ℓ sq').naturality (ε g).inv
  simp only [Functor.comp_map, ← upperShriekBaseChange_eq_upperShriekBaseChangeNatTrans_app] at hn
  rw [relativeDualizingBaseChange, upperShriekBaseChange_paste_horiz ℓ sq' sq _]
  simp only [relativeDualizingBaseChange, Functor.map_comp, Category.assoc]
  rw [← (R f'').map_comp, hUnit, (R f'').map_comp, ← reassoc_of% hn]

end BaseChange

section Constant

variable {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

/-- The constant coefficient comparison at the identity is the pullback identity
comparison. -/
theorem upperStarFromPointIso_atIdentity (C : D (point k)) :
    (upperStarFromPointIso ℓ C (𝟙 X)).hom = (Lid X).hom.app ((L (toPoint X)).obj C) := by
  rw [← cancel_epi ((Lcomp (𝟙 X) (toPoint X)).hom.app C)]
  simp only [upperStarFromPointIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, eqToIso.hom,
    Iso.hom_inv_id_app_assoc, boundedConstructibleUpperStarComp_id_left_app]

/-- The dualizing complex of a smooth curve is the pullback of the shifted Tate twist
from the base point. -/
def dualizingCurveToConstant (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] :
    dualizingComplex' ℓ X ≅
      (L (toPoint X)).obj (boundedConstructibleTateTwist ℓ (point k) 1 2) :=
  haveI : SmoothOfRelativeDimension 1 (toPoint X).left := by
    rw [toPoint_left]
    infer_instance
  (asIso (smoothPurityMap ℓ (toPoint X) 1)).symm ≪≫
    (boundedConstructibleUpperStarTateTwistIso ℓ (toPoint X) 1 2).symm

end Constant

section Product

variable {A X T X' T' : Over (Spec (.of k))}
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType T'.hom] [QuasiCompact T'.hom] [IsSeparated T'.hom]
  {p : X ⟶ T} {q : X ⟶ A} {p' : X' ⟶ T'} {t : T' ⟶ T} {j : X' ⟶ X}

/-- Read the relative dualizing complex of a product from the constant expression
for the dualizing complex of its fixed factor. -/
def relativeDualizingFromConstant (sq : IsPullback q p (toPoint A) (toPoint T))
    {C : D (point k)} (ν : (L (toPoint A)).obj C ⟶ dualizingComplex' ℓ A) :
    (L (toPoint X)).obj C ⟶ (R p).obj (𝟙_ (D T)) :=
  (upperStarFromPointIso ℓ C q).inv ≫ (L q).map ν ≫ relativeDualizingBaseChange ℓ sq

/-- The product comparison is compatible with change of parameter scheme. -/
theorem relativeDualizingFromConstant_baseChange
    (sq : IsPullback q p (toPoint A) (toPoint T)) (sj : IsPullback j p' p t)
    {C : D (point k)} (ν : (L (toPoint A)).obj C ⟶ dualizingComplex' ℓ A) :
    (upperStarFromPointIso ℓ C j).inv ≫
        (L j).map (relativeDualizingFromConstant ℓ sq ν) ≫ relativeDualizingBaseChange ℓ sj =
      (upperStarFromPointIso ℓ C (j ≫ q)).inv ≫ (L (j ≫ q)).map ν ≫
        relativeDualizingBaseChange ℓ (sj.paste_horiz sq) := by
  have hComp :
      (upperStarFromPointIso ℓ C j).inv ≫ (L j).map (upperStarFromPointIso ℓ C q).inv =
        (upperStarFromPointIso ℓ C (j ≫ q)).inv ≫
          (Lcomp j q).hom.app ((L (toPoint A)).obj C) := by
    rw [← cancel_epi ((upperStarFromPointIso ℓ C (j ≫ q)).hom),
      Iso.hom_inv_id_assoc, ← upperStarFromPointIso_paste ℓ C j q]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id, (L j).map_id]
    exact Category.comp_id _
  have hn := (Lcomp j q).hom.naturality ν
  simp only [Functor.comp_map] at hn
  simp only [relativeDualizingFromConstant, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hComp, ← reassoc_of% hn, relativeDualizingBaseChange_paste_horiz ℓ sq sj]

private theorem relativeDualizingBaseChange_of_eq_id
    {p₁ : A ⟶ A} {p₂ : point k ⟶ point k} (h₁ : p₁ = 𝟙 A) (h₂ : p₂ = 𝟙 (point k))
    (sq : IsPullback p₁ (toPoint A) (toPoint A) p₂) {C : D (point k)}
    (ν : (L (toPoint A)).obj C ⟶ dualizingComplex' ℓ A) :
    (upperStarFromPointIso ℓ C p₁).inv ≫ (L p₁).map ν ≫ relativeDualizingBaseChange ℓ sq = ν := by
  subst p₁ p₂
  have h := (Lid A).hom.naturality ν
  simp only [Functor.id_map] at h
  rw [relativeDualizingBaseChange_identity, h, ← upperStarFromPointIso_atIdentity ℓ (X := A) C,
    Iso.inv_hom_id_assoc]

/-- On a rational fibre identified with the fixed factor, the product comparison is the
chosen comparison on that factor. -/
theorem relativeDualizingFromConstant_rationalFibre
    (sq : IsPullback q p (toPoint A) (toPoint T)) {a : RationalPoint T} {j : A ⟶ X}
    (sj : IsPullback j (toPoint A) p a) (hj : j ≫ q = 𝟙 A)
    {C : D (point k)} (ν : (L (toPoint A)).obj C ⟶ dualizingComplex' ℓ A) :
    (upperStarFromPointIso ℓ C j).inv ≫
      (L j).map (relativeDualizingFromConstant ℓ sq ν) ≫ relativeDualizingBaseChange ℓ sj = ν := by
  rw [relativeDualizingFromConstant_baseChange ℓ sq sj ν]
  exact relativeDualizingBaseChange_of_eq_id ℓ hj (toPoint_ext _ _) (sj.paste_horiz sq) ν

end Product

end Langlands.Henniart.Laumon
