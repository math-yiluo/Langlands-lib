import Langlands.GroupScheme.Loop.SpringerCriterion
import Langlands.GroupScheme.Loop.RigidityProof

/-! # Evaluation on the trivial torsor and the integral orbit criterion -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor

section

variable {S : Scheme.{u}} {G : GroupScheme S} {V : Over S} [ModObj G.X V]
  {B Z : Over S} (j : Z ⟶ B)
  [Flat ((baseChange B.hom).obj G).X.hom]
  [LocallyOfFinitePresentation ((baseChange B.hom).obj G).X.hom]

/-- Re-express a test object over the original base via the intermediate base. -/
def overIso : Z ≅ (Over.map B.hom).obj (Over.mk j.left) :=
  Over.isoMk (Iso.refl Z.left) ((Category.id_comp _).trans (Over.w j))

variable (s : (trivial ((baseChange B.hom).obj G)).SectionMap V)

/-- Evaluate an equivariant map on the unit section of the trivial torsor. -/
def unitValue : B ⟶ V :=
  (overIso (𝟙 B)).hom ≫ SectionMap.value s (1 : Over.mk (𝟙 B.left) ⟶
    ((baseChange B.hom).obj G).X)

private theorem restrict_unitValue :
    (overIso j).hom ≫ SectionMap.value s
      (1 : Over.mk j.left ⟶ ((baseChange B.hom).obj G).X) = j ≫ unitValue s := by
  let t : Over.mk j.left ⟶ Over.mk (𝟙 B.left) := toDisc _
  have h := SectionMap.value_comp s t
    (1 : Over.mk (𝟙 B.left) ⟶ ((baseChange B.hom).obj G).X)
  rw [MonObj.comp_one] at h
  rw [h, unitValue, ← Category.assoc, ← Category.assoc]
  congr 1

theorem value_of_trivial (g : Over.mk j.left ⟶ ((baseChange B.hom).obj G).X) :
    (overIso j).hom ≫ SectionMap.value s g = sectionsEquiv G j g • (j ≫ unitValue s) := by
  have h := SectionMap.value_smul s g
    (1 : Over.mk j.left ⟶ ((baseChange B.hom).obj G).X)
  change SectionMap.value s
    (g * (1 : Over.mk j.left ⟶ ((baseChange B.hom).obj G).X)) = _ at h
  rw [mul_one] at h
  rw [h, ModObj.comp_smul, restrict_unitValue]
  rfl

private def orbit {T : Scheme.{u}} {H : GroupScheme T} {Y : Over T}
    [ModObj H.X Y] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (y : Over.mk (𝟙 T) ⟶ Y) : (trivial H).EquivariantMap Y where
  hom := (𝟙 H.X) • (toUnit H.X ≫ y)
  equivariant g x := by
    change (g * (show _ ⟶ H.X from x)) ≫ ((𝟙 H.X) • (toUnit H.X ≫ y)) =
      g • (x ≫ ((𝟙 H.X) • (toUnit H.X ≫ y)))
    rw [ModObj.comp_smul, ModObj.comp_smul, Category.comp_id, Category.comp_id,
      comp_toUnit_assoc, comp_toUnit_assoc, mul_smul]

theorem unitValue_surjective :
    Function.Surjective (unitValue (G := G) (B := B) (V := V)) := by
  intro y
  let := TwistBaseChange.action B.hom G V
  let e := TwistBaseChange.point B.hom V (Over.mk (𝟙 B.left))
  let z := e.symm ((overIso (𝟙 B)).inv ≫ y)
  let H := (baseChange B.hom).obj G
  refine ⟨orbit (H := H) z, ?_⟩
  change (overIso (𝟙 B)).hom ≫ e ((1 : Over.mk (𝟙 B.left) ⟶ H.X) ≫
    ((𝟙 H.X) • (toUnit H.X ≫ z))) = y
  rw [ModObj.comp_smul, Category.comp_id, comp_toUnit_assoc, one_smul]
  have h : toUnit (Over.mk (𝟙 B.left)) = 𝟙 (Over.mk (𝟙 B.left)) :=
    Subsingleton.elim _ _
  rw [h, Category.id_comp, show e z = _ from e.apply_symm_apply _, Iso.hom_inv_id_assoc]

end

theorem loopCriterion : LoopCriterionStatement.{u} := by
  intro k G _ _ D A g
  rw [ofCoset_mk, D.mem_fibre_iff]
  let B := discSpec A
  let P := trivial (discGroup G A)
  have h (s : P.SectionMap D.V) :
      SectionMap.value s (ofLoop G g).frame = toUnit _ ≫ D.gamma ↔
      puncture A ≫ unitValue (B := B) s =
        (g⁻¹ : puncturedSpec A ⟶ G.X) • (toUnit _ ≫ D.gamma) := by
    rw [← cancel_epi (overIso (puncture A)).hom, comp_toUnit_assoc]
    rw [show (ofLoop G g).frame = (sectionsEquiv G (puncture A)).symm g from rfl,
      value_of_trivial, (sectionsEquiv G (puncture A)).apply_symm_apply g]
    exact (eq_inv_smul_iff (g := (show puncturedSpec A ⟶ G.X from g))
      (a := puncture A ≫ unitValue (B := B) s) (b := toUnit _ ≫ D.gamma)).symm
  constructor
  · rintro ⟨⟨s, hs⟩⟩
    exact ⟨_, (h s).mp hs⟩
  · rintro ⟨y, hy⟩
    obtain ⟨s, rfl⟩ := unitValue_surjective (G := G) (B := B) (V := D.V) y
    exact ⟨⟨s, (h s).mpr hy⟩⟩

theorem sectionUniqueness : SectionUniquenessStatement.{u} := by
  intro k G D _ A x
  let Y := (Over.pullback (discSpec A).hom).obj D.V
  let := TwistBaseChange.action (discSpec A).hom G D.V
  have : IsSeparated Y.hom :=
    inferInstanceAs (IsSeparated (pullback.snd D.V.hom (discSpec A).hom))
  refine ⟨fun s t => Subtype.ext (x.ext_of_frame (Y := Y) s.val t.val ?_)⟩
  exact (TwistBaseChange.point _ _ _).injective (s.property.trans t.property.symm)

theorem criterion : CriterionStatement.{u} :=
  ⟨loopCriterion, sectionUniqueness⟩

end Langlands.GroupScheme.Loop.SpringerDatum
