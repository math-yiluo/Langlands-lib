import Langlands.Global.AdelicRelativeEisensteinLevi
import Langlands.Global.AdelicEisensteinStandardizationReduction
import Langlands.Global.AdelicCharacterParameterPullback

/-! # Parameter restriction to an intrinsic nested parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {J₁ J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam J₁ J)

omit [NumberField F] in
/-- The projection of the smaller ambient parabolic onto the inner parabolic of the
target Levi, obtained by restricting the outer Levi retraction. -/
def innerParabolicProjection : fam.P J₁ ⟶ t.P := by
  let rep : (SubgroupFunctor.range t.p).IsRepresentedBy t.p :=
    t.parabolic.isClosedSubgroup.isRepresentedBy_range
  have hproj : SubgroupFunctor.range (t.inclusion ≫ t.projection) ≤ SubgroupFunctor.range t.p := by
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ t.inclusion.hom.hom ∈ (SubgroupFunctor.range t.inclusion).carrier X :=
      SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [t.pullback_eq, SubgroupFunctor.mem_comap] at hy
    simpa only [Grp.comp_hom_hom, ← Category.assoc] using hy
  exact rep.factorHom (t.inclusion ≫ t.projection) hproj

omit [NumberField F] in
theorem innerParabolicProjection_comp :
    t.innerParabolicProjection ≫ t.p = t.inclusion ≫ t.projection := by
  unfold innerParabolicProjection
  exact SubgroupFunctor.IsRepresentedBy.factorHom_comp _ _ _

omit [NumberField F] in
theorem ambientParabolicHom_comp_innerParabolicProjection :
    t.ambientParabolicHom ≫ t.innerParabolicProjection = 𝟙 t.P := by
  apply t.parabolic.isClosedSubgroup.isRepresentedBy_range.hom_ext
  rw [Category.assoc, t.innerParabolicProjection_comp, ← Category.assoc, t.ambientParabolicHom_comp,
    Category.assoc, t.section_projection, Category.comp_id, Category.id_comp]

omit [NumberField F] in
/-- Every intrinsic parameter comes from an ambient parameter via the retraction. -/
theorem parameterRestrict_ambientParabolicHom_surjective :
    Function.Surjective (parameterRestrict (F := F) t.ambientParabolicHom) := by
  intro lam
  refine ⟨parameterRestrict t.innerParabolicProjection lam, ?_⟩
  change ((parameterRestrict t.ambientParabolicHom).comp (parameterRestrict t.innerParabolicProjection)) lam = lam
  rw [← parameterRestrict_comp, t.ambientParabolicHom_comp_innerParabolicProjection,
    parameterRestrict_id, LinearMap.id_apply]

omit [NumberField F] in
theorem ambientParabolicHom_imaginaryParameter (x : RealCharacterParameter F (fam.P J₁)) :
    parameterRestrict t.ambientParabolicHom (imaginaryParameter F (fam.P J₁) x) =
      imaginaryParameter F t.P (realCharacterParameterPullback t.ambientParabolicHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
