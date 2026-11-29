import Langlands.GroupScheme.Descent.FpqcSchemeSolutionOperations

/-! # Group schemes from fpqc scheme solutions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

universe u

namespace Langlands.GroupScheme.Descent.SchemeSolution

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} {D : Datum p G}
  (s : SchemeSolution D) [Flat p] [Surjective p] [QuasiCompact p]

private theorem localSection_fpqcInv :
    s.localSection s.fpqcInv = (s.localSection (𝟙 s.obj))⁻¹ := by
  simpa only [Category.id_comp] using s.localSection_comp_fpqcInv (𝟙 s.obj)

/-- The descended operations make the scheme solution a group object. -/
@[instance_reducible] def fpqcGroupObj : GrpObj s.obj where
  one := s.fpqcOne
  mul := s.fpqcMul
  inv := s.fpqcInv
  one_mul := by
    apply s.fpqcLocalSection_injective
    simp only [localSection_comp_fpqcMul, whiskerRight_fst, whiskerRight_snd,
      localSection_comp_fpqcOne, one_mul, leftUnitor_hom]
  mul_one := by
    apply s.fpqcLocalSection_injective
    simp only [localSection_comp_fpqcMul, whiskerLeft_fst, whiskerLeft_snd,
      localSection_comp_fpqcOne, mul_one, rightUnitor_hom]
  mul_assoc := by
    apply s.fpqcLocalSection_injective
    rw [← Category.assoc, s.localSection_comp_fpqcMul, s.localSection_comp_fpqcMul]
    simp only [whiskerRight_fst, whiskerRight_snd, Category.assoc,
      whiskerLeft_fst, whiskerLeft_snd, associator_hom_fst]
    rw [← Category.assoc (α_ s.obj s.obj s.obj).hom,
      s.localSection_comp_fpqcMul, s.localSection_comp_fpqcMul]
    simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd, mul_assoc]
  left_inv := by
    apply s.fpqcLocalSection_injective
    simp only [localSection_comp_fpqcMul, lift_fst, lift_snd,
      s.localSection_fpqcInv, inv_mul_cancel, localSection_comp_fpqcOne]
  right_inv := by
    apply s.fpqcLocalSection_injective
    simp only [localSection_comp_fpqcMul, lift_fst, lift_snd,
      s.localSection_fpqcInv, mul_inv_cancel, localSection_comp_fpqcOne]

/-- The quotient scheme endowed with its descended group operations. -/
def fpqcGroupScheme : GroupScheme B :=
  letI := s.fpqcGroupObj
  Grp.mk s.obj

/-- The pullback comparison preserves the group operations constructed by descent. -/
theorem fpqcIso_isMonHom :
    letI := s.fpqcGroupObj
    IsMonHom s.iso.hom := by
  let := s.fpqcGroupObj
  constructor
  · rw [Functor.obj.η_def, Category.assoc]
    change Functor.LaxMonoidal.ε (Over.pullback p) ≫ s.localSection s.fpqcOne = _
    have h := s.localSection_comp_fpqcOne (𝟙 _)
    rw [Category.id_comp] at h
    rw [h, MonObj.comp_one, ← MonObj.one_eq_one]
  · rw [Functor.obj.μ_def, Category.assoc]
    change Functor.LaxMonoidal.μ (Over.pullback p) s.obj s.obj ≫
      s.localSection s.fpqcMul = _
    have h := s.localSection_comp_fpqcMul (𝟙 _)
    simp only [Category.id_comp] at h
    rw [h, MonObj.comp_mul]
    simp only [localSection, ← Category.assoc, Functor.Monoidal.μ_fst,
      Functor.Monoidal.μ_snd]
    simp only [Hom.mul_def, lift_fst_comp_snd_comp]

/-- The pullback comparison as an isomorphism of group schemes. -/
def fpqcGroupIso : (baseChange p).obj s.fpqcGroupScheme ≅ G := by
  letI := s.fpqcGroupObj
  letI := s.fpqcIso_isMonHom
  exact Grp.mkIso' s.iso

@[simp] theorem fpqcGroupIso_hom : s.fpqcGroupIso.hom.hom.hom = s.iso.hom := rfl

@[reassoc] private theorem map_fst {T U : Scheme.{u}} (q : T ⟶ U)
    {H I : GroupScheme U} (a : H ⟶ I) :
    ((baseChange q).map a).hom.hom.left ≫ pullback.fst I.X.hom q =
      pullback.fst H.X.hom q ≫ a.hom.hom.left :=
  pullback.lift_fst _ _ _

/-- The pullback comparison intertwines the canonical and supplied Čech data. -/
theorem fpqcGroupIso_compatible :
    Compatible (canonicalDatum p s.fpqcGroupScheme) D s.fpqcGroupIso.hom := by
  let H := s.fpqcGroupScheme
  let e := s.fpqcGroupIso.hom
  let l := (baseChange (Descent.fst p)).map e ≫ D.overlap.hom
  let r := (canonicalOverlap p H).hom ≫ (baseChange (Descent.snd p)).map e
  have hb : l.hom.hom.left ≫ pullback.snd G.X.hom (Descent.snd p) =
      r.hom.hom.left ≫ pullback.snd G.X.hom (Descent.snd p) :=
    (Over.w l.hom.hom).trans (Over.w r.hom.hom).symm
  have he : e.hom.hom.left ≫ s.proj = pullback.fst s.obj.hom p := s.iso_hom_proj
  change l = r
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply s.square.hom_ext
    · simpa only [Category.assoc, pullback.condition] using
        congrArg (fun k => k ≫ Descent.snd p) hb
    · change ((baseChange (Descent.fst p)).map e).hom.hom.left ≫
          (D.overlap.hom.hom.hom.left ≫ pullback.fst G.X.hom (Descent.snd p)) ≫ s.proj =
        ((canonicalOverlap p H).hom.hom.hom.left ≫
          ((baseChange (Descent.snd p)).map e).hom.hom.left) ≫
            pullback.fst G.X.hom (Descent.snd p) ≫ s.proj
      rw [show D.overlap.hom.hom.hom.left ≫ pullback.fst G.X.hom (Descent.snd p) =
        D.target from rfl, ← s.relation]
      simp only [Category.assoc, Datum.source, map_fst_assoc, he]
      exact (canonicalOverlap_fst p H).symm
  · exact hb

/-- A scheme solution of a group-scheme datum along an fpqc morphism lifts to a solution. -/
def fpqcSolution : Solution D where
  obj := s.fpqcGroupScheme
  iso := s.fpqcGroupIso
  compatible := s.fpqcGroupIso_compatible

end Langlands.GroupScheme.Descent.SchemeSolution
