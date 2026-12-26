import Langlands.Stabilization.Ordinary.Local.LeviRegularShift
import Langlands.Stabilization.Geometric.Descent.JordanPart
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.Stabilization.Ordinary.Local.GenericLeviCentralizerProof

/-! # Regular central translates in a cocharacter Levi -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Filter Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Stabilization.Geometric Langlands.Stabilization.Geometric.Descent
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

variable {k : Type u} [Field k] [CharZero k]

/-- Every point lies in its full centralizer, so torality of that centralizer
already supplies geometric semisimplicity in all representations. -/
private theorem regularOfToral (M : Component k) (x : M.points)
    (hT : IsTorus (fullCentralizer M.reductive x).group) : M.StronglyRegular x := by
  refine ⟨?_, hT⟩
  let Z := fullCentralizer M.reductive x
  have hx : x ∈ (SubgroupFunctor.range Z.hom).carrier (𝟙_ _) := by
    have hu : toUnit (𝟙_ (Over (Spec (CommRingCat.of k)))) = 𝟙 _ := toUnit_unique _ _
    rw [Z.represents.2, mem_pointCentralizer, hu, Category.id_comp]
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hx
  intro n ρ
  rw [← hz, ← MatrixRepresentation.rationalMatrix_restrict ρ Z.hom z,
    JordanComponents.rationalMatrix_eq_affineMatrix]
  let : IsAffineHom Z.group.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom Z.group.X.hom
  let f : CommAlgCat.of k k ⟶ CommAlgCat.of k (AlgebraicClosure k) :=
    CommAlgCat.ofHom (Algebra.ofId _ _)
  have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType Z.group
    hT.isMultiplicativeType (ρ.restrict Z.hom)
    ((algSpec _).map f.op ≫ rationalPointEquiv k Z.group.X z)
  erw [MatrixRepresentation.affineMatrix_naturality] at h
  exact h

private theorem regularShiftInLevi (M : Component k) (x z : M.points)
    (hx : M.StronglyRegular x) (hz : z ∈ (center M.G).carrier (Over.mk (𝟙 _))) :
    M.StronglyRegular (z * x) := by
  have he : M.G.pointCentralizer (z * x) = M.G.pointCentralizer x := by
    apply SubgroupFunctor.ext
    intro T
    apply Subgroup.ext
    intro y
    have h := (hz T (toUnit T) y).eq.symm
    rw [mem_pointCentralizer, mem_pointCentralizer, MonObj.comp_mul, ← mul_assoc, h,
      mul_assoc, mul_assoc, mul_right_inj]
  have hr : (M.G.pointCentralizer (z * x)).IsRepresentedBy (fullCentralizer M.reductive x).hom := by
    rw [he]
    exact (fullCentralizer M.reductive x).represents
  exact regularOfToral M _ (IsTorus.of_iso
    ((fullCentralizer M.reductive (z * x)).represents.isoOfIsRepresentedBy hr) hx.2)

private theorem representIntersection (M G : Component k) (j : M.G ⟶ G.G)
    [Mono j.hom.hom] (x : M.points) :
    (SubgroupFunctor.range j ⊓ G.G.pointCentralizer (rationalPoints.map j x)).IsRepresentedBy
      ((fullCentralizer M.reductive x).hom ≫ j) := by
  let Z := fullCentralizer M.reductive x
  have : Mono Z.hom.hom.hom := Z.represents.1
  constructor
  · rw [Grp.comp_hom_hom]
    exact mono_comp _ _
  apply SubgroupFunctor.ext
  intro T
  apply Subgroup.ext
  intro y
  rw [SubgroupFunctor.inf_carrier, Subgroup.mem_inf]
  have hc (a : T ⟶ M.G.X) : a ≫ j.hom.hom ∈
      (G.G.pointCentralizer (rationalPoints.map j x)).carrier T ↔
      a ∈ (M.G.pointCentralizer x).carrier T := by
    rw [mem_pointCentralizer, mem_pointCentralizer, ← cancel_mono j.hom.hom,
      MonObj.mul_comp, MonObj.mul_comp, Category.assoc, rationalPoints.map_apply]
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact ⟨SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩, (hc _).mpr (Z.represents.2.le T ⟨a, rfl⟩)⟩
  · rintro ⟨hy, h⟩
    obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp (Z.represents.2.ge T ((hc a).mp h))
    exact SubgroupFunctor.mem_range.mpr ⟨b, by rw [Grp.comp_hom_hom, ← Category.assoc, hb]⟩

/-- Translate within a Levi while making the ambient full centralizer a torus. -/
theorem leviRegularShift : LeviRegularShiftStatement.{u} := by
  intro k _ _ M G j χ hj
  let := hj.1
  have hχ : SubgroupFunctor.range χ ≤ Dynamic.centralizer χ := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer]
    exact range_le_torusCentralizer χ
  let ψ := hj.factorHom χ hχ
  have he : ψ ≫ j = χ := hj.factorHom_comp _ _
  have hc : IsCentral ψ := by
    intro T t V a y
    have hy := hj.2.le V (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
    rw [← torusCentralizer_gm_eq_dynamicCentralizer] at hy
    apply (commute_iff_eq _ _).mpr
    apply (cancel_mono j.hom.hom).mp
    simpa only [MonObj.mul_comp, Category.assoc, Category.id_comp, ← he, Grp.comp_hom_hom]
      using (hy V (𝟙 V) (a ≫ t)).eq.symm
  refine ⟨ψ, he, hc, ?_⟩
  intro x hx
  refine ⟨fun t => regularShiftInLevi M x _ hx (hc _ t), ?_⟩
  let := G.reductive.isAffineHom
  let := G.reductive.smooth
  have h := genericLeviCentralizer k G.G χ (rationalPoints.map j x)
    (hj.2.le _ (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩))
  filter_upwards [h] with t ht
  have hmap : rationalPoints.map j (rationalPoints.map ψ t) = rationalPoints.map χ t := by
    rw [← he, rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
      Grp.comp_hom_hom, Category.assoc]
  rw [map_mul, hmap]
  apply regularOfToral
  have hr := representIntersection M G j x
  rw [hj.2, ← ht] at hr
  exact IsTorus.of_iso ((fullCentralizer G.reductive _).represents.isoOfIsRepresentedBy hr) hx.2

end Langlands.Stabilization.Ordinary.Local
