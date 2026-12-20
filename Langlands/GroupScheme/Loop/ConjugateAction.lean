import Langlands.GroupScheme.Loop.FrameTranslationProof
import Langlands.GroupScheme.Loop.SpringerPicardAction
import Langlands.GroupScheme.Loop.SpringerCriterionProof

/-! # Change of frame for conjugate integral actions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

section
variable {S : Scheme.{u}} {J H G : GroupScheme S}

/-- An integral section of the ambient group conjugates two maps into it,
with the change of source given by `e`. -/
def Conjugates (θ : J ⟶ G) (φ : H ⟶ G) (e : J ≅ H) (r : 𝟙_ (Over S) ⟶ G.X) : Prop :=
  ∀ {W : Over S} (j : W ⟶ J.X), (toUnit W ≫ r) * (j ≫ θ.hom.hom) =
    (j ≫ e.hom.hom.hom ≫ φ.hom.hom) * (toUnit W ≫ r)

variable {θ : J ⟶ G} {φ : H ⟶ G} {e : J ≅ H} {r : 𝟙_ (Over S) ⟶ G.X}

theorem Conjugates.symm (c : Conjugates θ φ e r) : Conjugates φ θ e.symm r⁻¹ := by
  intro W h
  have he : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 H.X :=
    congrArg (fun f : H ⟶ H => f.hom.hom) e.inv_hom_id
  have a := c (h ≫ e.inv.hom.hom)
  rw [Category.assoc, Category.assoc, ← Category.assoc e.inv.hom.hom, he, Category.id_comp] at a
  rw [Iso.symm_hom, GrpObj.comp_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, a,
    mul_inv_cancel_right]

end

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}
  {J H G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {θ : J ⟶ G} {φ : H ⟶ G} {e : J ≅ H}

/-- The loop on each test algebra obtained by restricting one disc section. -/
def sectionLoopAt (r : 𝟙_ _ ⟶ G.X) (A : CommAlgCat.{u} k) : (loop G).obj A :=
  toUnit (puncturedSpec A) ≫ r

variable {r : 𝟙_ _ ⟶ G.X}

theorem sectionLoopAt_map (f : A ⟶ B) :
    (loop G).map f (sectionLoopAt r A) = sectionLoopAt r B :=
  comp_toUnit_assoc (puncturedSpecMap f) _

theorem sectionLoopAt_inv : sectionLoopAt r⁻¹ A = (sectionLoopAt r A)⁻¹ :=
  GrpObj.comp_inv _ _

private theorem sectionLoopAt_point {W : Over (discSpec A).left}
    (t : W ⟶ Over.mk (puncture A).left) :
    baseChangePointsEquiv (discSpec A).hom G W
        (t ≫ (loopEquiv G A).symm (sectionLoopAt r A)) =
      toUnit _ ≫ r := by
  let i := SpringerDatum.overIso (puncture A)
  have hr : baseChangePointsEquiv (discSpec A).hom G (Over.mk (puncture A).left)
      ((loopEquiv G A).symm (sectionLoopAt r A)) = i.inv ≫ sectionLoopAt r A := by
    apply Over.OverMorphism.ext
    exact (sectionsEquiv_symm_fst G (puncture A) (sectionLoopAt r A)).trans
      (Category.id_comp _).symm
  rw [baseChangePointsEquiv_naturality, hr]
  change _ ≫ i.inv ≫ toUnit _ ≫ r = _
  rw [comp_toUnit_assoc, comp_toUnit_assoc]

theorem Conjugates.puncture_mul (c : Conjugates θ φ e r) {W : Over (discSpec A).left}
    (j : W ⟶ (discGroup J A).X) (t : W ⟶ Over.mk (puncture A).left) :
    (t ≫ (loopEquiv G A).symm (sectionLoopAt r A)) *
        (j ≫ ((baseChange (discSpec A).hom).map θ).hom.hom) =
      (j ≫ ((baseChange (discSpec A).hom).map e.hom).hom.hom ≫
        ((baseChange (discSpec A).hom).map φ).hom.hom) *
      (t ≫ (loopEquiv G A).symm (sectionLoopAt r A)) := by
  apply (baseChangePointsEquiv (discSpec A).hom G W).injective
  rw [map_mul, map_mul, sectionLoopAt_point, ← Category.assoc j _ _,
    baseChangePointsEquiv_comp, baseChangePointsEquiv_comp, baseChangePointsEquiv_comp,
    Category.assoc]
  exact c _

/-- Reframe a torsor and transport its integral action along the inverse
centralizer isomorphism. -/
def Framed.IntegralAction.conjugate {x : Framed G A} (a : x.IntegralAction θ)
    (c : Conjugates θ φ e r) : (x.reframe (sectionLoopAt r A)).IntegralAction φ where
  action := a.action.restrict ((baseChange (discSpec A).hom).map e.inv)
  commute h g p := by
    rw [SchemeAction.restrict_act, SchemeAction.restrict_act]
    exact a.commute _ _ _
  frame h t := by
    have q := Conjugates.puncture_mul (Conjugates.symm c) h t
    rw [Iso.symm_hom, sectionLoopAt_inv, map_inv, GrpObj.comp_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      eq_mul_inv_iff_mul_eq] at q
    dsimp only [reframe]
    rw [SchemeAction.restrict_act, ModObj.comp_smul, a.commute, a.frame,
      ← mul_smul, ← mul_smul, Category.assoc]
    congr 1
    symm
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, q, mul_inv_cancel_right]

/-- Converse to `SpringerDatum.Extends`. An extension of the action already
suffices to produce a section with the prescribed value on the puncture. -/
def SpringerDatum.DetectedBy (D : SpringerDatum G) (θ : J ⟶ G) : Prop :=
  ∀ {A : CommAlgCat.{u} k} (x : Framed G A), x.IntegralAction θ → Nonempty (D.Sections x)

namespace Conjugates

variable {D E : SpringerDatum G} (c : Conjugates θ φ e r)

include c in
theorem translate_mem (hD : D.Extends θ) (hE : E.DetectedBy φ)
    (z : Grassmannian G A) (hz : z ∈ D.fibre.obj A) :
    translate (sectionLoopAt r A) z ∈ E.fibre.obj A := by
  induction z using Quotient.inductionOn with
  | _ x =>
    obtain ⟨s⟩ := (D.mem_fibre_iff x).mp hz
    obtain ⟨a⟩ := hD x s
    exact (E.mem_fibre_iff _).mpr (hE _ (a.conjugate c))

/-- Translation on the full section locus, including nontrivial torsors. -/
def fibreMap (c : Conjugates θ φ e r) (hD : D.Extends θ) (hE : E.DetectedBy φ) :
    D.fibre.toFunctor ⟶ E.fibre.toFunctor where
  app A := TypeCat.ofHom fun z =>
    ⟨translate (sectionLoopAt r A) z.val, translate_mem c hD hE _ z.property⟩
  naturality A B f := by
    ext z
    apply Subtype.ext
    change translate (sectionLoopAt r B) (mapGrassmannian G f z.val) =
      mapGrassmannian G f (translate (sectionLoopAt r A) z.val)
    rw [map_translate, sectionLoopAt_map]

/-- Integral conjugacy identifies the section loci when each is characterized
by extension of its integral action. -/
def fibreIso (c : Conjugates θ φ e r) (hD : D.Extends θ) (hD' : D.DetectedBy θ)
    (hE : E.Extends φ) (hE' : E.DetectedBy φ) : D.fibre.toFunctor ≅ E.fibre.toFunctor where
  hom := fibreMap c hD hE'
  inv := fibreMap (symm c) hE hD'
  hom_inv_id := by
    ext A z
    apply Subtype.ext
    change translate (sectionLoopAt r⁻¹ A) (translate (sectionLoopAt r A) z.val) = z.val
    rw [← translate_mul, sectionLoopAt_inv, inv_mul_cancel, translate_one]
  inv_hom_id := by
    ext A z
    apply Subtype.ext
    change translate (sectionLoopAt r A) (translate (sectionLoopAt r⁻¹ A) z.val) = z.val
    rw [← translate_mul, sectionLoopAt_inv, mul_inv_cancel, translate_one]

end Conjugates
end Langlands.GroupScheme.Loop
