import Langlands.Correspondence.Laumon.RelativeSectionIntegration
import WeilConjectures.SmoothPurity.UpperShriekBaseChangePasting
import WeilConjectures.TraceFormula.PurityBaseChangeRestriction

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" Z => Dᵇc(Over.left Z)⟦Λ⟧
local notation "L" => boundedConstructibleUpperStar Λ ℓ
local notation "R" => boundedConstructibleUpperShriek ℓ
local notation "ε" g => pullbackUnitIso ℓ g
local notation "Lcomp" => boundedConstructibleUpperStarComp Λ ℓ
local notation "Rcomp" => boundedConstructibleUpperShriekComp_padicAlgCl ℓ

section Square

variable {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- Pull back a class supported along `f` to the support of its cartesian base change. -/
def pullbackRelativeClass (sq : IsPullback g' f' f g)
    {C : D Y} (γ : 𝟙_ (D X) ⟶ (R f).obj C) :
    𝟙_ (D X') ⟶ (R f').obj ((L g).obj C) :=
  (ε g').hom ≫ (L g').map γ ≫ upperShriekBaseChange ℓ sq C

/-- Pullback of a relative class commutes with a map of coefficient complexes. -/
theorem pullbackRelativeClass_naturality (sq : IsPullback g' f' f g) {C C' : D Y}
    (γ : 𝟙_ (D X) ⟶ (R f).obj C) (a : C ⟶ C') :
    pullbackRelativeClass ℓ sq (γ ≫ (R f).map a) =
      pullbackRelativeClass ℓ sq γ ≫ (R f').map ((L g).map a) := by
  have h := (upperShriekBaseChangeNatTrans ℓ sq).naturality a
  simp only [Functor.comp_map, ← upperShriekBaseChange_eq_upperShriekBaseChangeNatTrans_app] at h
  simp only [pullbackRelativeClass, Functor.map_comp, Category.assoc]
  rw [h]

variable {X'' Y'' : Over (Spec (.of k))}
  [LocallyOfFiniteType X''.hom] [QuasiCompact X''.hom] [IsSeparated X''.hom]
  [LocallyOfFiniteType Y''.hom] [QuasiCompact Y''.hom] [IsSeparated Y''.hom]

private theorem pullbackUnitIso_comp_hom (p : X'' ⟶ X') (q : X' ⟶ X) :
    (ε (p ≫ q)).hom ≫ (Lcomp p q).hom.app (𝟙_ (D X)) =
      (ε p).hom ≫ (L p).map (ε q).hom := by
  rw [← cancel_mono ((L p).map (ε q).inv ≫ (ε p).inv)]
  unfold pullbackUnitIso
  rw [Category.assoc, boundedConstructibleUpperStarComp_hom_app_unit]
  simp only [Iso.hom_inv_id, Category.assoc]
  rw [← (L p).map_comp_assoc, Iso.hom_inv_id, (L p).map_id, Category.id_comp, Iso.hom_inv_id]

/-- The two iterated pullback unit isomorphisms agree through the comparison for
a commutative square. -/
theorem pullbackUnitIso_square_hom (sq : CommSq g' f' f g) :
    (ε f').hom ≫ (L f').map (ε g).hom ≫
        (boundedConstructiblePullbackSquareComparison Λ ℓ sq).hom.app (𝟙_ (D Y)) =
      (ε g').hom ≫ (L g').map (ε f).hom := by
  have hCast {a b : X' ⟶ Y} (h : a = b) :
      (ε a).hom ≫ eqToHom (congrArg (fun c : X' ⟶ Y ↦ (L c).obj (𝟙_ (D Y))) h) =
        (ε b).hom := by
    subst b
    simp only [eqToHom_refl, Category.comp_id]
  rw [boundedConstructiblePullbackSquareComparison_hom_app,
    ← reassoc_of% (pullbackUnitIso_comp_hom ℓ f' g), Iso.hom_inv_id_app_assoc,
    reassoc_of% (hCast sq.w.symm), pullbackUnitIso_comp_hom ℓ g' f]

/-- Pullback of relative classes is compatible with composing changes of base. -/
theorem pullbackRelativeClass_paste_horiz (sq : IsPullback g' f' f g)
    {f'' : X'' ⟶ Y''} {h : Y'' ⟶ Y'} {h' : X'' ⟶ X'}
    (sq' : IsPullback h' f'' f' h) {C : D Y} (γ : 𝟙_ (D X) ⟶ (R f).obj C) :
    pullbackRelativeClass ℓ (sq'.paste_horiz sq) γ =
      pullbackRelativeClass ℓ sq' (pullbackRelativeClass ℓ sq γ) ≫
        (R f'').map ((Lcomp h g).inv.app C) := by
  have hNat := (Lcomp h' g').hom.naturality γ
  simp only [Functor.comp_map] at hNat
  simp only [pullbackRelativeClass, Functor.map_comp]
  rw [upperShriekBaseChange_paste_horiz ℓ sq' sq C]
  simp only [Category.assoc]
  rw [reassoc_of% hNat, reassoc_of% (pullbackUnitIso_comp_hom ℓ h' g')]

private def composeExceptionalClass (i : X'' ⟶ X) (f : X ⟶ Y) {C : D Y}
    (γ : 𝟙_ (D X'') ⟶ (R i).obj ((R f).obj C)) :
    𝟙_ (D X'') ⟶ (R (i ≫ f)).obj C :=
  let e : (R i).obj ((R f).obj C) ⟶ (R (i ≫ f)).obj C := ((Rcomp i f).app C).inv
  γ ≫ e

set_option maxHeartbeats 600000 in
/-- When a support map is composed with a second map, base change of a relative class
applies the two exceptional base-change maps in succession. -/
theorem pullbackRelativeClass_paste_vert (sq : IsPullback g' f' f g)
    {i : X'' ⟶ X} {i' : Y'' ⟶ X'} {v : Y'' ⟶ X''}
    (sq' : IsPullback v i' i g') {C : D Y}
    (γ : 𝟙_ (D X'') ⟶ (R i).obj ((R f).obj C)) :
    pullbackRelativeClass ℓ (C := C) (sq'.paste_vert sq) (composeExceptionalClass ℓ i f γ) ≫
        (Rcomp i' f').hom.app ((L g).obj C) =
      pullbackRelativeClass ℓ (C := (R f).obj C) sq' γ ≫
        (R i').map (upperShriekBaseChange ℓ sq C) := by
  simp only [pullbackRelativeClass, composeExceptionalClass, Iso.app_inv, Functor.map_comp,
    Category.assoc]
  rw [upperShriekBaseChange_paste_vert ℓ sq sq' C]
  rw [← (L v).map_comp_assoc ((Rcomp i f).inv.app C) ((Rcomp i f).hom.app C),
    Iso.inv_hom_id_app, (L v).map_id, Category.id_comp]

end Square

section Relative

variable {W A Z X T Z' X' T' : Over (Spec (.of k))}
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
  [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType T'.hom] [QuasiCompact T'.hom] [IsSeparated T'.hom]
  {z : W ⟶ A} {F : X ⟶ A} {q : Z ⟶ W} {i : Z ⟶ X}

/-- Pull back a supported class and read it in the relative coefficient complex of the
composite support map. -/
def relativeSupportedClass (sq : IsPullback q i z F) (p : X ⟶ T) {C : D A} {K : D T}
    (γ : 𝟙_ (D W) ⟶ (R z).obj C) (θ : (L F).obj C ⟶ (R p).obj K) :
    𝟙_ (D Z) ⟶ (R (i ≫ p)).obj K :=
  pullbackRelativeClass ℓ sq γ ≫ (R i).map θ ≫ (Rcomp i p).inv.app K

/-- The class on the composite support pulls back to the class of the pulled-back support,
with the coefficient comparison transported by exceptional base change. -/
theorem pullback_relativeSupportedClass (sq : IsPullback q i z F)
    {p : X ⟶ T} {u : X' ⟶ X} {p' : X' ⟶ T'} {t : T' ⟶ T}
    (sp : IsPullback u p' p t) {i' : Z' ⟶ X'} {v : Z' ⟶ Z}
    (si : IsPullback v i' i u) {C : D A} {K : D T}
    (γ : 𝟙_ (D W) ⟶ (R z).obj C) (θ : (L F).obj C ⟶ (R p).obj K) :
    pullbackRelativeClass ℓ (si.paste_vert sp) (relativeSupportedClass ℓ sq p γ θ) =
      relativeSupportedClass ℓ (si.paste_horiz sq) p' γ
        ((Lcomp u F).hom.app C ≫ (L u).map θ ≫ upperShriekBaseChange ℓ sp K) := by
  have hHoriz := pullbackRelativeClass_paste_horiz ℓ sq si γ
  rw [← cancel_mono ((Rcomp i' p').hom.app ((L t).obj K))]
  simp only [relativeSupportedClass, Category.assoc]
  rw [Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rw [← Category.assoc (pullbackRelativeClass ℓ sq γ) ((R i).map θ)]
  change pullbackRelativeClass ℓ (C := K) (si.paste_vert sp)
      (composeExceptionalClass ℓ i p (pullbackRelativeClass ℓ sq γ ≫ (R i).map θ)) ≫
        (Rcomp i' p').hom.app ((L t).obj K) = _
  rw [pullbackRelativeClass_paste_vert ℓ sp si (C := K)
      (pullbackRelativeClass ℓ sq γ ≫ (R i).map θ),
    pullbackRelativeClass_naturality ℓ si (pullbackRelativeClass ℓ sq γ) θ, hHoriz]
  simp only [Functor.map_comp, Category.assoc]
  rw [← (R i').map_comp_assoc ((Lcomp u F).inv.app C) ((Lcomp u F).hom.app C),
    Iso.inv_hom_id_app, (R i').map_id, Category.id_comp]

end Relative

end Langlands.Henniart.Laumon
