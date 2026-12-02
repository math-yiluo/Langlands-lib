import Langlands.MathlibBase
import WeilConjectures.TraceFormula.SupportedClass

/-!
# Correspondence classes of tensor-unit coefficient maps

A unital exceptional projection formula identifies the correspondence class of a section of
`S N` with its transpose under `P ⊣ S`, viewed in the internal hom from the unit.
Naturality transfers the identity to any coefficient object isomorphic to the unit.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace Langlands.Henniart.Laumon

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D]

/-- The isomorphism `N ≅ RHom(𝟙, N) ≅ RHom(M, N)` for an isomorphism `εM : 𝟙 ≅ M`. The closed
structure is an explicit argument, to be found by unification. -/
def unitIhomIso (inst : MonoidalClosed D) {M : D} (εM : 𝟙_ D ≅ M) (N : D) :
    N ≅ (ihom M).obj N :=
  haveI := isIso_pre_app εM.inv N
  unitNatIso.app N ≪≫ asIso ((pre εM.inv).app N)

/-- The left projection morphism at the units is the left unitor followed by the unit of `F`,
when the projection morphism is unital. -/
private lemma leftProjection_unit_unit [BraidedCategory C] [BraidedCategory D]
    {F : D ⥤ C} {P : C ⥤ D}
    (pf : curriedTensorInsertFunctor₁ P ⟶
      curriedTensorPost P ⋙ (Functor.whiskeringLeft D C D).obj F)
    (εF : 𝟙_ C ≅ F.obj (𝟙_ D))
    (hpf : (pf.app (𝟙_ C)).app (𝟙_ D) =
      (ρ_ (P.obj (𝟙_ C))).hom ≫ P.map ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ εF.hom)) :
    Verdier.leftProjection pf (𝟙_ D) (𝟙_ C) =
      (λ_ (P.obj (𝟙_ C))).hom ≫ P.map ((λ_ (𝟙_ C)).inv ≫ εF.hom ▷ 𝟙_ C) := by
  rw [Verdier.leftProjection, hpf]
  simp only [Category.assoc]
  rw [← Category.assoc (β_ (𝟙_ D) (P.obj (𝟙_ C))).hom, braiding_rightUnitor, ← P.map_comp]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_right, ← Category.assoc (ρ_ (𝟙_ C)).inv,
    rightUnitor_inv_braiding]

/-- The class of a section of `S N`, read as a coefficient map from `F M` using
`M ≅ 𝟙` and `F 𝟙 ≅ 𝟙`, is the exceptional adjoint of the section followed by
the identification `N ≅ [M, N]`. -/
lemma correspondenceClassEquiv_symm_of_unit [BraidedCategory C] [BraidedCategory D]
    [MonoidalClosed D] {F : D ⥤ C} {P : C ⥤ D} {S : D ⥤ C} (adj : P ⊣ S)
    (pf : curriedTensorInsertFunctor₁ P ⟶
      curriedTensorPost P ⋙ (Functor.whiskeringLeft D C D).obj F)
    (εF : 𝟙_ C ≅ F.obj (𝟙_ D))
    (hpf : (pf.app (𝟙_ C)).app (𝟙_ D) =
      (ρ_ (P.obj (𝟙_ C))).hom ≫ P.map ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ εF.hom))
    {M N : D} (εM : 𝟙_ D ≅ M) [IsIso ((pf.app (𝟙_ C)).app M)] (ι : 𝟙_ C ⟶ S.obj N) :
    (Verdier.correspondenceClassEquiv adj pf M N).symm (F.map εM.inv ≫ εF.inv ≫ ι) =
      (adj.homEquiv _ _).symm ι ≫ (unitIhomIso _ εM N).hom := by
  have : IsIso ((pf.app (𝟙_ C)).app (𝟙_ D)) := by
    rw [hpf]
    infer_instance
  have hLP : Verdier.leftProjection pf (𝟙_ D) (𝟙_ C) ≫ P.map (ρ_ (F.obj (𝟙_ D))).hom =
      (λ_ (P.obj (𝟙_ C))).hom ≫ P.map εF.hom := by
    rw [leftProjection_unit_unit pf εF hpf, Category.assoc, ← P.map_comp, Category.assoc,
      MonoidalCategory.rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  have hUnit :
      (Verdier.correspondenceClassEquiv adj pf (𝟙_ D) N).symm (εF.inv ≫ ι) =
        (adj.homEquiv _ _).symm ι ≫ unitNatIso.hom.app N := by
    apply uncurry_injective
    rw [Verdier.uncurry_correspondenceClassEquiv_symm, ← Category.assoc, hLP,
      Adjunction.homEquiv_naturality_left_symm, Category.assoc, ← P.map_comp_assoc,
      Iso.hom_inv_id, P.map_id, Category.id_comp,
      uncurry_natural_left, unitNatIso_hom_app, uncurry_curry, leftUnitor_naturality]
  apply (Verdier.correspondenceClassEquiv adj pf M N).injective
  rw [Equiv.apply_symm_apply]
  change _ = Verdier.correspondenceClassEquiv adj pf M N
    ((adj.homEquiv _ _).symm ι ≫ (unitNatIso.hom.app N ≫ (pre εM.inv).app N))
  rw [← Category.assoc ((adj.homEquiv _ _).symm ι), ← hUnit,
    Verdier.correspondenceClassEquiv_naturality_left,
    Equiv.apply_symm_apply]

/-- Inverting a commuting square of isomorphisms gives the reverse square. -/
private lemma iso_inv_comp_inv {A : Type*} [Category A] {W X Y Z : A}
    (a : W ≅ X) (b : X ≅ Z) (c : W ≅ Y) (d : Y ≅ Z)
    (h : a.hom ≫ b.hom = c.hom ≫ d.hom) :
    b.inv ≫ a.inv = d.inv ≫ c.inv := by
  calc
    b.inv ≫ a.inv = b.inv ≫ a.inv ≫ (c.hom ≫ d.hom) ≫ d.inv ≫ c.inv := by simp
    _ = b.inv ≫ a.inv ≫ (a.hom ≫ b.hom) ≫ d.inv ≫ c.inv := by rw [h]
    _ = d.inv ≫ c.inv := by simp

/-- The supported class of the transported unit map is the exceptional adjoint of the
section read through `N ≅ [M, N] ≅ K`. -/
lemma homEquiv_class_comp_of_unit
    {C' : Type*} {instC : Category C'} {instMC : MonoidalCategory C'}
    {instBC : BraidedCategory C'} {D' : Type*} {instD : Category D'}
    {instMD : MonoidalCategory D'} {instBD : BraidedCategory D'} {instCD : MonoidalClosed D'}
    {F : D' ⥤ C'} {P : C' ⥤ D'} {S : D' ⥤ C'} (adj : P ⊣ S)
    (pf : curriedTensorInsertFunctor₁ P ⟶
      curriedTensorPost P ⋙ (Functor.whiskeringLeft D' C' D').obj F)
    (εF : 𝟙_ C' ≅ F.obj (𝟙_ D'))
    (hpf : (pf.app (𝟙_ C')).app (𝟙_ D') =
      (ρ_ (P.obj (𝟙_ C'))).hom ≫ P.map ((ρ_ (𝟙_ C')).inv ≫ 𝟙_ C' ◁ εF.hom))
    {M N K : D'} (εM : 𝟙_ D' ≅ M) {hIso : IsIso ((pf.app (𝟙_ C')).app M)}
    {A B : C'} (εA : 𝟙_ C' ≅ A) (eA : A ≅ F.obj M) (eB : B ≅ S.obj N)
    (hεA : εA.hom ≫ eA.hom = εF.hom ≫ F.map εM.hom) (ι : 𝟙_ C' ⟶ B)
    (g : (ihom M).obj N ⟶ K) (w : P.obj (𝟙_ C') ⟶ K)
    (hw : w = (Verdier.correspondenceClassEquiv adj pf M N).symm
      (eA.inv ≫ (εA.inv ≫ ι) ≫ eB.hom) ≫ g) :
    adj.homEquiv _ _ w = (ι ≫ eB.hom) ≫ S.map ((unitIhomIso instCD εM N).hom ≫ g) := by
  have hi := iso_inv_comp_inv εA eA εF (F.mapIso εM) hεA
  rw [hw, ← Category.assoc eA.inv, reassoc_of% hi]
  simp only [Functor.mapIso_inv, Category.assoc]
  rw [correspondenceClassEquiv_symm_of_unit adj pf εF hpf εM (ι ≫ eB.hom),
    Category.assoc, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  exact Category.assoc _ _ _

end Langlands.Henniart.Laumon
