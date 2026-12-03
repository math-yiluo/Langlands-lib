import Langlands.MathlibBase
import WeilConjectures.TraceFormula.BaseChangeCoherence
import WeilConjectures.TraceFormula.Specialization.ComponentUnitClass

/-!
# Pullback of morphisms with proper support

The compact-support exchange identifies the pullback of a proper support's
pushforward of the unit with the pushforward of the unit on the new support.
The identification carries the relative unit class to the relative unit class.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

universe u

namespace AlgebraicGeometry.ProEtale.CondensedRing

private lemma map_components_eq_of_comp_eq
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B C₁ D₁ E : C} {a : A ⟶ B} {b : B ⟶ C₁} {c : C₁ ⟶ D₁}
    {d : A ⟶ E} {e : E ⟶ D₁} (h : a ≫ b ≫ c = d ≫ e) :
    F.map a ≫ F.map b ≫ F.map c = F.map d ≫ F.map e := by
  simpa only [Functor.map_comp] using congrArg (fun z ↦ F.map z) h

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "C[" f "," g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "A[" f "]" => boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ f
local notation "E[" sq "]" => boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
local notation "W[" sq "]" => boundedConstructiblePullbackSquareComparison Λ ℓ sq
local notation "e" => Functor.Monoidal.εIso
local notation "unit(" Z ")" => (𝟙_ (Dᵇc(Over.left Z)⟦Λ⟧))

section Square

variable {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The pullback comparison around a commutative square respects the monoidal units. -/
lemma pullbackSquareComparison_hom_app_comp_εIso_inv (sq : CommSq g' f' f g) :
    W[sq].hom.app unit(Y) ≫
        L[g'].map (e L[f]).inv ≫ (e L[g']).inv =
      L[f'].map (e L[g]).inv ≫ (e L[f']).inv := by
  have hcast {a b : X' ⟶ Y} (h : a = b) :
      eqToHom (congrArg (fun m ↦ L[m].obj (𝟙_ _)) h) ≫ (e L[b]).inv =
        (e L[a]).inv := by
    subst b
    simp
  rw [boundedConstructiblePullbackSquareComparison_hom_app, Category.assoc, Category.assoc,
    boundedConstructibleUpperStarComp_hom_app_unit, hcast sq.w.symm,
    ← boundedConstructibleUpperStarComp_hom_app_unit ℓ f' g, Iso.inv_hom_id_app_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Compact-support base change on the unit, with the pullback of the unit identified with the
unit on the new support. -/
def lowerShriekUnitBaseChangeIso (sq : IsPullback g' f' f g) :
    L[g].obj (R[f].obj unit(X)) ≅ R[f'].obj unit(X') := by
  haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  let exchange : R[f] ⋙ L[g] ≅ L[g'] ⋙ R[f'] :=
    asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)
  let baseChange : L[g].obj (R[f].obj unit(X)) ≅ R[f'].obj (L[g'].obj unit(X)) :=
    exchange.app unit(X)
  let ε : L[g'].obj unit(X) ≅ unit(X') := (e L[g']).symm
  let unitImage : R[f'].obj (L[g'].obj unit(X)) ≅ R[f'].obj unit(X') := R[f'].mapIso ε
  exact baseChange ≪≫ unitImage

set_option backward.isDefEq.respectTransparency false in
lemma lowerShriekUnitBaseChangeIso_hom (sq : IsPullback g' f' f g) :
    (lowerShriekUnitBaseChangeIso ℓ sq).hom =
      (show L[g].obj (R[f].obj unit(X)) ⟶ R[f'].obj (L[g'].obj unit(X)) from
        (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app unit(X)) ≫
        R[f'].map (e L[g']).inv := rfl

set_option backward.isDefEq.respectTransparency false in
lemma properUnitClass_eq_unit_comp_map (f : X ⟶ Y) [IsProper f.left] :
    properUnitClass ℓ f =
      (show unit(Y) ⟶ R[f].obj (L[f].obj unit(Y)) from
        (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ f).unit.app unit(Y)) ≫
      R[f].map (show L[f].obj unit(Y) ⟶ unit(X) from (e L[f]).inv) := by
  simp only [properUnitClass, boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl,
    Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Iso.symm_hom,
    Category.assoc]
  have h := (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f).inv.naturality
    (e L[f]).inv
  rw [h]

private lemma map_adjunctionUnit_comp_baseChange (sq : IsPullback g' f' f g)
    [IsProper f.left] [IsProper f'.left] (M : Dᵇc(Y.left)⟦Λ⟧) :
    L[g].map (A[f].unit.app M) ≫ E[sq].app (L[f].obj M) =
      A[f'].unit.app (L[g].obj M) ≫ R[f'].map (W[sq.toCommSq].hom.app M) :=
  @map_unit_app_comp_boundedConstructibleLowerShriekBaseChange_padicAlgCl_app
    ℓ _ k _ _ _ X Y X' Y' _ _ _ _ _ _ _ _ _ _ _ _ f g f' g' sq _ _ M

set_option backward.isDefEq.respectTransparency false in
private lemma map_properUnitClass_comp_baseChange (sq : IsPullback g' f' f g)
    [IsProper f.left] [IsProper f'.left] :
    L[g].map (properUnitClass ℓ f) ≫ E[sq].app unit(X) =
      (L[g].map (A[f].unit.app unit(Y)) ≫ E[sq].app (L[f].obj unit(Y))) ≫
        R[f'].map (L[g'].map (e L[f]).inv) := by
  have hn := E[sq].naturality (e L[f]).inv
  simp only [Functor.comp_map] at hn
  rw [properUnitClass_eq_unit_comp_map, Functor.map_comp, Category.assoc, hn, Category.assoc]

set_option maxHeartbeats 1600000 in
private lemma normalized_baseChange_comp_units (sq : CommSq g' f' f g) :
    R[f'].map (W[sq].hom.app unit(Y)) ≫
      R[f'].map (L[g'].map (e L[f]).inv) ≫ R[f'].map (e L[g']).inv =
      R[f'].map (L[f'].map (e L[g]).inv) ≫ R[f'].map (e L[f']).inv :=
  map_components_eq_of_comp_eq R[f']
    (pullbackSquareComparison_hom_app_comp_εIso_inv ℓ sq)

set_option backward.isDefEq.respectTransparency false in
/-- A cartesian square with proper vertical maps preserves the relative unit class. -/
theorem map_properUnitClass_comp_lowerShriekUnitBaseChangeIso_hom
    (sq : IsPullback g' f' f g) [IsProper f.left] [IsProper f'.left] :
    (e L[g]).hom ≫ L[g].map (properUnitClass ℓ f) ≫
        (lowerShriekUnitBaseChangeIso ℓ sq).hom =
      properUnitClass ℓ f' := by
  have hη := A[f'].unit_naturality (e L[g]).inv
  rw [lowerShriekUnitBaseChangeIso_hom, ← Category.assoc (L[g].map (properUnitClass ℓ f)),
    map_properUnitClass_comp_baseChange ℓ sq, map_adjunctionUnit_comp_baseChange ℓ sq unit(Y)]
  simp only [Category.assoc]
  rw [normalized_baseChange_comp_units ℓ sq.toCommSq, reassoc_of% hη, Iso.hom_inv_id_assoc,
    properUnitClass_eq_unit_comp_map]

set_option backward.isDefEq.respectTransparency false in
/-- Pull back a morphism with support using compact-support exchange. -/
def supportedClassPullback (sq : IsPullback g' f' f g) {M : Dᵇc(Y.left)⟦Λ⟧} :
    (R[f].obj unit(X) ⟶ M) →+
      (R[f'].obj unit(X') ⟶ L[g].obj M) where
  toFun z := (lowerShriekUnitBaseChangeIso ℓ sq).inv ≫ L[g].map z
  map_zero' := by simp
  map_add' a b := by simp [Preadditive.comp_add]

@[simp]
lemma supportedClassPullback_apply (sq : IsPullback g' f' f g) {M : Dᵇc(Y.left)⟦Λ⟧}
    (z : R[f].obj unit(X) ⟶ M) :
    supportedClassPullback ℓ sq z = (lowerShriekUnitBaseChangeIso ℓ sq).inv ≫ L[g].map z :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Supported pullback is natural in the coefficient object. -/
theorem supportedClassPullback_comp (sq : IsPullback g' f' f g) {M N : Dᵇc(Y.left)⟦Λ⟧}
    (z : R[f].obj unit(X) ⟶ M) (α : M ⟶ N) :
    supportedClassPullback ℓ sq (z ≫ α) =
      supportedClassPullback ℓ sq z ≫ L[g].map α := by
  simp only [supportedClassPullback_apply, Functor.map_comp, Category.assoc]

end Square

section Pasting

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Over (Spec (.of k))}
  [LocallyOfFiniteType X₁.hom] [QuasiCompact X₁.hom] [IsSeparated X₁.hom]
  [LocallyOfFiniteType X₂.hom] [QuasiCompact X₂.hom] [IsSeparated X₂.hom]
  [LocallyOfFiniteType X₃.hom] [QuasiCompact X₃.hom] [IsSeparated X₃.hom]
  [LocallyOfFiniteType Y₁.hom] [QuasiCompact Y₁.hom] [IsSeparated Y₁.hom]
  [LocallyOfFiniteType Y₂.hom] [QuasiCompact Y₂.hom] [IsSeparated Y₂.hom]
  [LocallyOfFiniteType Y₃.hom] [QuasiCompact Y₃.hom] [IsSeparated Y₃.hom]

variable {g'₁ : X₁ ⟶ X₂} {g'₂ : X₂ ⟶ X₃} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f : X₃ ⟶ Y₃}
  {g₁ : Y₁ ⟶ Y₂} {g₂ : Y₂ ⟶ Y₃}

set_option backward.isDefEq.respectTransparency false in
lemma lowerShriekUnitBaseChangeIso_hom_paste_horiz
    (sq₁ : IsPullback g'₁ f₁ f₂ g₁) (sq₂ : IsPullback g'₂ f₂ f g₂) :
    (lowerShriekUnitBaseChangeIso ℓ (sq₁.paste_horiz sq₂)).hom =
      C[g₁, g₂].hom.app (R[f].obj unit(X₃)) ≫
        L[g₁].map (lowerShriekUnitBaseChangeIso ℓ sq₂).hom ≫
        (lowerShriekUnitBaseChangeIso ℓ sq₁).hom := by
  have hn := (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₁).naturality
    (e L[g'₂]).inv
  simp only [Functor.comp_map] at hn
  simp only [lowerShriekUnitBaseChangeIso_hom]
  rw [boundedConstructibleLowerShriekBaseChange_padicAlgCl_paste_horiz ℓ sq₁ sq₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, ← R[f₁].map_comp, ← R[f₁].map_comp,
    ← boundedConstructibleUpperStarComp_hom_app_unit, Iso.inv_hom_id_app_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Successive ordinary pullbacks of a supported morphism agree with pullback along the
composite, through the ordinary pullback composition isomorphism on the coefficient. -/
theorem supportedClassPullback_paste_horiz
    (sq₁ : IsPullback g'₁ f₁ f₂ g₁) (sq₂ : IsPullback g'₂ f₂ f g₂) {M : Dᵇc(Y₃.left)⟦Λ⟧}
    (z : R[f].obj unit(X₃) ⟶ M) :
    supportedClassPullback ℓ (sq₁.paste_horiz sq₂) z ≫ C[g₁, g₂].hom.app M =
      supportedClassPullback ℓ sq₁ (supportedClassPullback ℓ sq₂ z) := by
  rw [← cancel_epi (lowerShriekUnitBaseChangeIso ℓ (sq₁.paste_horiz sq₂)).hom]
  have hn := C[g₁, g₂].hom.naturality z
  simp only [Functor.comp_map] at hn
  simp only [supportedClassPullback_apply, Iso.hom_inv_id_assoc, Functor.map_comp,
    Category.assoc]
  rw [lowerShriekUnitBaseChangeIso_hom_paste_horiz ℓ sq₁ sq₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← L[g₁].map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact hn

end Pasting

section ProperSupport

variable {A X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option backward.isDefEq.respectTransparency false in
/-- The unit of a proper morphism of supports induces a map of their pushforwards. -/
def properSupportComparison (r : A ⟶ X) (f : X ⟶ Y) [IsProper r.left] :
    R[f].obj unit(X) ⟶ R[r ≫ f].obj unit(A) :=
  R[f].map (properUnitClass ℓ r) ≫
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ r f).inv.app unit(A)

end ProperSupport

section ProperSupportBaseChange

variable {A₁ A₂ X₁ X₂ Y₁ Y₂ : Over (Spec (.of k))}
  [LocallyOfFiniteType A₁.hom] [QuasiCompact A₁.hom] [IsSeparated A₁.hom]
  [LocallyOfFiniteType A₂.hom] [QuasiCompact A₂.hom] [IsSeparated A₂.hom]
  [LocallyOfFiniteType X₁.hom] [QuasiCompact X₁.hom] [IsSeparated X₁.hom]
  [LocallyOfFiniteType X₂.hom] [QuasiCompact X₂.hom] [IsSeparated X₂.hom]
  [LocallyOfFiniteType Y₁.hom] [QuasiCompact Y₁.hom] [IsSeparated Y₁.hom]
  [LocallyOfFiniteType Y₂.hom] [QuasiCompact Y₂.hom] [IsSeparated Y₂.hom]
  {h : A₁ ⟶ A₂} {q : X₁ ⟶ X₂} {g : Y₁ ⟶ Y₂}
  {r₁ : A₁ ⟶ X₁} {r₂ : A₂ ⟶ X₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
  [IsProper r₁.left] [IsProper r₂.left]

set_option backward.isDefEq.respectTransparency false in
/-- The proper-support comparison commutes with compact-support base change. -/
theorem properSupportComparison_baseChange (sq₁ : IsPullback h r₁ r₂ q)
    (sq₂ : IsPullback q f₁ f₂ g) :
    (lowerShriekUnitBaseChangeIso ℓ sq₂).hom ≫ properSupportComparison ℓ r₁ f₁ =
      L[g].map (properSupportComparison ℓ r₂ f₂) ≫
        (lowerShriekUnitBaseChangeIso ℓ (sq₁.paste_vert sq₂)).hom := by
  have hu : L[q].map (properUnitClass ℓ r₂) ≫ (lowerShriekUnitBaseChangeIso ℓ sq₁).hom =
      (e L[q]).inv ≫ properUnitClass ℓ r₁ := by
    rw [← cancel_epi (e L[q]).hom, Iso.hom_inv_id_assoc]
    exact map_properUnitClass_comp_lowerShriekUnitBaseChangeIso_hom ℓ sq₁
  have hn := (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₂).naturality
    (properUnitClass ℓ r₂)
  have hc := (boundedConstructibleLowerShriekComp_padicAlgCl ℓ r₁ f₁).inv.naturality
    (e L[h]).inv
  simp only [Functor.comp_map] at hn hc
  simp only [lowerShriekUnitBaseChangeIso_hom] at hu
  have hu' := congrArg R[f₁].map hu
  simp only [Functor.map_comp] at hu'
  simp only [properSupportComparison, lowerShriekUnitBaseChangeIso_hom]
  rw [boundedConstructibleLowerShriekBaseChange_padicAlgCl_paste_vert ℓ sq₁ sq₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [← L[g].map_comp_assoc
      ((boundedConstructibleLowerShriekComp_padicAlgCl ℓ r₂ f₂).inv.app unit(A₂)),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% hn, ← hc, reassoc_of% hu']

set_option backward.isDefEq.respectTransparency false in
/-- Changing proper support commutes with ordinary pullback of a supported morphism. -/
theorem supportedClassPullback_properSupportComparison (sq₁ : IsPullback h r₁ r₂ q)
    (sq₂ : IsPullback q f₁ f₂ g) {M : Dᵇc(Y₂.left)⟦Λ⟧}
    (z : R[r₂ ≫ f₂].obj unit(A₂) ⟶ M) :
    supportedClassPullback ℓ sq₂ (properSupportComparison ℓ r₂ f₂ ≫ z) =
      properSupportComparison ℓ r₁ f₁ ≫
        supportedClassPullback ℓ (sq₁.paste_vert sq₂) z := by
  rw [← cancel_epi (lowerShriekUnitBaseChangeIso ℓ sq₂).hom]
  simp only [supportedClassPullback_apply, Iso.hom_inv_id_assoc, Functor.map_comp]
  rw [← Category.assoc (lowerShriekUnitBaseChangeIso ℓ sq₂).hom,
    properSupportComparison_baseChange ℓ sq₁ sq₂, Category.assoc, Iso.hom_inv_id_assoc]

end ProperSupportBaseChange

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.map_properUnitClass_comp_lowerShriekUnitBaseChangeIso_hom
#print axioms AlgebraicGeometry.ProEtale.CondensedRing.supportedClassPullback_paste_horiz
#print axioms AlgebraicGeometry.ProEtale.CondensedRing.supportedClassPullback_properSupportComparison
