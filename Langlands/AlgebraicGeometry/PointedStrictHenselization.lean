import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationUniversal
import WeilConjectures.AlgebraicGeometry.Strict.Henselization.StrictHenselizationCanonicalMap
import WeilConjectures.AlgebraicGeometry.Strict.Henselization.StrictHenselizationClosedFiberComparison

/-! # Pointed maps of strict henselizations -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.AlgebraicGeometry

open Scheme

variable {X Y S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- The geometric point of the small strict henselization. -/
noncomputable abbrev strictHenselizationPoint (x : Spec (.of Ω) ⟶ X) :
    Spec (.of Ω) ⟶ strictHenselizationScheme x :=
  Spec.map (CommRingCat.ofHom (strictHenselizationRingPointEvaluation x))

/-- The comparison from the small strict henselization to the affine neighbourhood model. -/
noncomputable def strictHenselizationComparison (x : Spec (.of Ω) ⟶ X) :
    strictHenselizationScheme x ≅ strictLocalization x :=
  Scheme.Spec.mapIso (smallStrictHenselizationColimitIso x).symm.op

@[reassoc (attr := simp)]
theorem strictHenselizationComparison_hom_toBase (x : Spec (.of Ω) ⟶ X) :
    (strictHenselizationComparison x).hom ≫ strictLocalizationToBase x =
      strictHenselizationStructuralMap x :=
  smallStrictHenselizationColimitIso_toBase x

set_option backward.isDefEq.respectTransparency false in
private theorem pointEvaluation_eq_eval (x : Spec (.of Ω) ⟶ X) :
    CommRingCat.ofHom (strictHenselizationPointEvaluation x) = strictHenselizationEval x := by
  let : HasColimit (strictHenselizationDiagram x) := inferInstance
  apply (isColimitSmallStrictHenselizationCocone x).hom_ext
  intro j
  change (smallStrictHenselizationCocone x).ι.app j ≫
      (isColimitSmallStrictHenselizationCocone x).desc (strictHenselizationPointCocone x) = _
  rw [(isColimitSmallStrictHenselizationCocone x).fac]
  let V := (strictHenselizationAffineInclusion x).obj
    ((equivSmallModel.{u} (strictHenselizationNeighbourhoods x)).inverse.obj j.unop)
  change _ = colimit.ι (strictHenselizationDiagram x) (op V) ≫ strictHenselizationEval x
  rw [ι_strictHenselizationEval]
  rfl

@[reassoc (attr := simp)]
theorem strictHenselizationPoint_comparison (x : Spec (.of Ω) ⟶ X) :
    strictHenselizationPoint x ≫ (strictHenselizationComparison x).hom =
      Spec.map (strictHenselizationEval x) := by
  refine (congrArg (fun q : Spec (.of Ω) ⟶ strictHenselizationScheme x ↦
    q ≫ (strictHenselizationComparison x).hom)
    (Spec_map_strictHenselizationRingPointEvaluation x)).trans ?_
  change (Spec.map (CommRingCat.ofHom (strictHenselizationPointEvaluation x)) ≫
    Spec.map (smallStrictHenselizationColimitIso x).hom) ≫
      Spec.map (smallStrictHenselizationColimitIso x).inv = _
  rw [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  exact (Category.comp_id _).trans (congrArg Spec.map (pointEvaluation_eq_eval x))

@[reassoc (attr := simp)]
theorem strictHenselizationPoint_toBase (x : Spec (.of Ω) ⟶ X) :
    strictHenselizationPoint x ≫ strictHenselizationStructuralMap x = x := by
  rw [← strictHenselizationComparison_hom_toBase, strictHenselizationPoint_comparison_assoc,
    spec_map_strictHenselizationEval_comp_strictLocalizationToBase]

/-- The pointed strict-henselization map for a morphism with a specified image point. -/
noncomputable def strictHenselizationMapOfCompEq (f : X ⟶ Y)
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y} (h : x ≫ f = y) :
    strictHenselizationScheme x ⟶ strictHenselizationScheme y := by
  subst y
  exact Classical.choose (strictHenselizationMap_existsUnique f x)

@[reassoc (attr := simp)]
theorem strictHenselizationMapOfCompEq_toBase (f : X ⟶ Y)
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y} (h : x ≫ f = y) :
    strictHenselizationMapOfCompEq f h ≫ strictHenselizationStructuralMap y =
      strictHenselizationStructuralMap x ≫ f := by
  subst y
  exact (Classical.choose_spec (strictHenselizationMap_existsUnique f x)).1.1

@[reassoc (attr := simp)]
theorem strictHenselizationPoint_mapOfCompEq (f : X ⟶ Y)
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y} (h : x ≫ f = y) :
    strictHenselizationPoint x ≫ strictHenselizationMapOfCompEq f h =
      strictHenselizationPoint y := by
  subst y
  exact (Classical.choose_spec (strictHenselizationMap_existsUnique f x)).1.2

/-- The structure map and the geometric point characterize the pointed map. -/
theorem eq_strictHenselizationMapOfCompEq (f : X ⟶ Y)
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y} (h : x ≫ f = y)
    (a : strictHenselizationScheme x ⟶ strictHenselizationScheme y)
    (ha : a ≫ strictHenselizationStructuralMap y = strictHenselizationStructuralMap x ≫ f)
    (hp : strictHenselizationPoint x ≫ a = strictHenselizationPoint y) :
    a = strictHenselizationMapOfCompEq f h := by
  subst y
  exact (Classical.choose_spec (strictHenselizationMap_existsUnique f x)).2 a ⟨ha, hp⟩

@[reassoc]
theorem strictHenselizationMapOfCompEq_comp (f : X ⟶ Y) (g : Y ⟶ S)
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Y} {s : Spec (.of Ω) ⟶ S}
    (h : x ≫ f = y) (k : y ≫ g = s) (l : x ≫ (f ≫ g) = s) :
    strictHenselizationMapOfCompEq f h ≫ strictHenselizationMapOfCompEq g k =
      strictHenselizationMapOfCompEq (f ≫ g) l := by
  apply eq_strictHenselizationMapOfCompEq
  · simp
  · simp [← Category.assoc]

@[reassoc]
theorem strictHenselizationMapOfCompEq_comparison (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) :
    strictHenselizationMapOfCompEq f (x := x) rfl ≫ (strictHenselizationComparison (x ≫ f)).hom =
      (strictHenselizationComparison x).hom ≫ strictLocalizationMap f x := by
  have h : (strictHenselizationComparison x).hom ≫ strictLocalizationMap f x ≫
      (strictHenselizationComparison (x ≫ f)).inv = strictHenselizationMapOfCompEq f rfl := by
    apply eq_strictHenselizationMapOfCompEq
    · have hbase := (Iso.inv_comp_eq (strictHenselizationComparison (x ≫ f))).2
        (strictHenselizationComparison_hom_toBase (x ≫ f)).symm
      simp [hbase]
    · have hpoint := (Iso.comp_inv_eq (strictHenselizationComparison (x ≫ f))).2
        (strictHenselizationPoint_comparison (x ≫ f)).symm
      rw [← Category.assoc, ← Category.assoc, strictHenselizationPoint_comparison,
        spec_map_strictHenselizationEval_comp_strictLocalizationMap, hpoint]
  rw [← h]
  simp

end Langlands.AlgebraicGeometry
