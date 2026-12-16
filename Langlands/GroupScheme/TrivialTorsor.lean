import Langlands.GroupScheme.FppfTorsor
import Langlands.GroupScheme.CocycleTorsor

/-! # The regular fppf torsor and trivializations -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} (G : GroupScheme S)

/-- The fppf torsor with the regular left action. -/
abbrev trivial [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] : FppfTorsor G where
  X := G.X
  action := ModObj.regular G.X
  flat := inferInstance
  lfp := inferInstance
  surjective := CocycleTorsor.surjective_groupScheme_hom G
  isIso_leftSMul := by
    let : ModObj G.X G.X := ModObj.regular G.X
    refine ModObj.isIso_leftSMul_iff.mpr ?_
    intro Z x y
    change ∃! g : Z ⟶ G.X, g * x = y
    exact ⟨y * x⁻¹, inv_mul_cancel_right y x, fun g h => by rw [← h, mul_inv_cancel_right]⟩

variable {G} (P : FppfTorsor G) (s : Over.mk (𝟙 S) ⟶ P.X)

/-- The orbit map of a section. -/
def orbitMap : G.X ⟶ P.X := (𝟙 G.X) • (toUnit G.X ≫ s)

theorem comp_orbitMap {Z : Over S} (g : Z ⟶ G.X) :
    g ≫ P.orbitMap s = g • (toUnit Z ≫ s) := by
  rw [orbitMap, ModObj.comp_smul, Category.comp_id, ← Category.assoc, comp_toUnit]

instance isIso_orbitMap : IsIso (P.orbitMap s) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro Z
  rw [Function.bijective_iff_existsUnique]
  intro x
  change ∃! g : Z ⟶ G.X, g ≫ P.orbitMap s = x
  simp only [comp_orbitMap]
  exact P.simplyTransitive _ x

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The equivariant isomorphism from the trivial torsor specified by a section. -/
def ofSection : Hom (trivial G) P where
  iso := asIso (P.orbitMap s)
  equivariant g x := by
    change (g * (show _ ⟶ G.X from x)) ≫ P.orbitMap s = g • (x ≫ P.orbitMap s)
    rw [comp_orbitMap, comp_orbitMap, mul_smul]

theorem comp_ofSection {Z : Over S} (g : Z ⟶ G.X) :
    g ≫ (P.ofSection s).iso.hom = g • (toUnit Z ≫ s) :=
  P.comp_orbitMap s g

/-- The section obtained by evaluating an equivariant isomorphism at the unit. -/
def sectionOfHom (e : Hom (trivial G) P) : Over.mk (𝟙 S) ⟶ P.X :=
  (1 : Over.mk (𝟙 S) ⟶ G.X) ≫ e.iso.hom

theorem comp_hom {Z : Over S} (e : Hom (trivial G) P) (g : Z ⟶ G.X) :
    g ≫ e.iso.hom = g • (toUnit Z ≫ P.sectionOfHom e) := by
  have h := e.equivariant g (1 : Z ⟶ G.X)
  change (g * 1) ≫ e.iso.hom = g • ((1 : Z ⟶ G.X) ≫ e.iso.hom) at h
  rw [mul_one] at h
  rw [sectionOfHom, ← Category.assoc, MonObj.comp_one]
  exact h

/-- Evaluation at the identity classifies trivializations by sections. -/
def trivializationEquiv : Hom (trivial G) P ≃ (Over.mk (𝟙 S) ⟶ P.X) where
  toFun := P.sectionOfHom
  invFun x := P.ofSection x
  left_inv e := by
    apply Hom.ext
    apply Iso.ext
    have h := (P.comp_ofSection (P.sectionOfHom e) (𝟙 G.X)).trans
      (P.comp_hom e (𝟙 G.X)).symm
    exact (Category.id_comp _).symm.trans (h.trans (Category.id_comp _))
  right_inv x := by
    rw [sectionOfHom, comp_ofSection, one_smul]
    exact (congrArg (fun z => z ≫ x) (toUnit_unique _ (𝟙 _))).trans (Category.id_comp _)

end Langlands.GroupScheme.FppfTorsor
