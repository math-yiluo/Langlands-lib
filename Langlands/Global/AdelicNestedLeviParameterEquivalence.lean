import Langlands.Global.CuspidalTestExpansion.ProperPiece
import Langlands.Global.AdelicNestedSplitComponents
import Langlands.Global.AdelicWeylParameterEquivalence

/-! # The parameter equivalence for a parabolic inside a target Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J) (j : t.P ⟶ fam.P L)

omit [NumberField F] in
/-- The inner parabolic factor admits a retraction and contains the standard Levi of
`P_L` under its inclusion into `P_L`. -/
theorem innerParabolicFactor_maps (hLJ : L ≤ J)
    (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) :
    (∃ q : fam.P L ⟶ t.P, j ≫ q = 𝟙 t.P) ∧ (∃ l : fam.M L ⟶ t.P, l ≫ j = fam.l L) := by
  let hOuter := (fam.isCompatible J).parabolic.isClosedSubgroup.isRepresentedBy_range
  let hInner := t.parabolic.isClosedSubgroup.isRepresentedBy_range
  let hSmall := (fam.isCompatible L).parabolic.isClosedSubgroup.isRepresentedBy_range
  let v := fam.nestedLeviHom hLJ
  have hOuterFac : j ≫ t.inclusion = t.p ≫ fam.l J := by
    apply hOuter.hom_ext
    simpa only [Category.assoc, t.inclusion_comp] using hj
  have hLevi : fam.l L ≫ t.inclusion = v ≫ fam.l J := by
    apply hOuter.hom_ext
    simp only [Category.assoc, t.inclusion_comp, v, fam.nestedLeviHom_comp hLJ]
  have hPull (X : Over (Spec (CommRingCat.of F))) (x : X ⟶ (fam.P J).X)
      (hx : x ∈ (SubgroupFunctor.range t.inclusion).carrier X) :
      x ≫ t.projection.hom.hom ∈ (SubgroupFunctor.range t.p).carrier X := by
    rwa [t.pullback_eq, SubgroupFunctor.mem_comap] at hx
  have hqRange : SubgroupFunctor.range (t.inclusion ≫ t.projection) ≤ SubgroupFunctor.range t.p := by
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy := hPull X (y ≫ t.inclusion.hom.hom) (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
    simpa only [Grp.comp_hom_hom, Category.assoc] using hy
  let q := hInner.factorHom (t.inclusion ≫ t.projection) hqRange
  have hq : q ≫ t.p = t.inclusion ≫ t.projection := hInner.factorHom_comp _ _
  refine ⟨⟨q, ?_⟩, ?_⟩
  · apply hInner.hom_ext
    rw [Category.id_comp, Category.assoc, hq, ← Category.assoc, hOuterFac,
      Category.assoc, t.section_projection, Category.comp_id]
  have hvRange : SubgroupFunctor.range v ≤ SubgroupFunctor.range t.p := by
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : (y ≫ v.hom.hom) ≫ (fam.l J).hom.hom ∈ (SubgroupFunctor.range t.inclusion).carrier X := by
      refine SubgroupFunctor.mem_range.mpr ⟨y ≫ (fam.l L).hom.hom, ?_⟩
      rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, hLevi, Grp.comp_hom_hom]
    have ho := hPull X _ hy
    rw [Category.assoc, t.section_projection_hom, Category.comp_id] at ho
    exact ho
  let l := hInner.factorHom v hvRange
  have hl : l ≫ t.p = v := hInner.factorHom_comp _ _
  refine ⟨l, hSmall.hom_ext ?_⟩
  rw [Category.assoc, hj, ← Category.assoc l t.p, hl]
  exact fam.nestedLeviHom_comp hLJ

omit [NumberField F] in
/-- The rational character lattices are identified by restriction to the inner parabolic. -/
theorem characterRestrict_innerParabolic_bijective (hLJ : L ≤ J)
    (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) : Function.Bijective (characterRestrict j) := by
  obtain ⟨⟨q, hq⟩, l, hl⟩ := t.innerParabolicFactor_maps j hLJ hj
  constructor
  · intro a b he
    apply (fam.isCompatible L).levi.characterRestrict_bijective.injective
    simp only [← hl, characterRestrict_comp, AddMonoidHom.comp_apply, he]
  · intro a
    refine ⟨characterRestrict q a, ?_⟩
    change ((characterRestrict j).comp (characterRestrict q)) a = a
    rw [← characterRestrict_comp, hq, characterRestrict_id]
    rfl

/-- Restriction of the parameter to the inner parabolic gives a complex linear equivalence
and carries its real imaginary axis onto the intrinsic imaginary axis. -/
def NestedLeviParameterRestrictionStatement : Prop :=
  L ≤ J → j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J →
    ∃ e : ComplexCharacterParameter F (fam.P L) ≃ₗ[ℂ] ComplexCharacterParameter F t.P,
      e.toLinearMap = parameterRestrict j ∧
      e '' range (imaginaryParameter F (fam.P L)) = range (imaginaryParameter F t.P)

omit [NumberField F] in
set_option maxHeartbeats 950000 in
theorem nestedLeviParameterRestriction : t.NestedLeviParameterRestrictionStatement j := by
  intro hLJ hj
  let eZ := AddEquiv.ofBijective (characterRestrict j) (t.characterRestrict_innerParabolic_bijective j hLJ hj)
  let e := AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) eZ.toIntLinearEquiv
  let eR := AlgebraTensorModule.congr (LinearEquiv.refl ℝ ℝ) eZ.toIntLinearEquiv
  have hImag (x : RealCharacterParameter F (fam.P L)) :
      e (imaginaryParameter F (fam.P L) x) = imaginaryParameter F t.P (eR x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s a => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨e, ?_, ?_⟩
  · apply AlgebraTensorModule.ext
    intro s a
    rfl
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eR x, (hImag x).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨eR.symm x, rfl⟩, (hImag _).trans (congrArg _ (eR.apply_symm_apply x))⟩

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
