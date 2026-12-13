import Langlands.BaseChange.Unitary.RationalRelativeWeylCoordinates
import Langlands.BaseChange.Unitary.UnramifiedRootDescent
import Langlands.BaseChange.Unitary.SimilitudeRootSigns
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # Countability and simple reflections for rational Borel models -/

noncomputable section

open AlgebraicGeometry Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}

theorem RationalBorelModel.secondCountable (M : RationalBorelModel k B) :
    SecondCountableTopology G := by
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : Smooth M.group.X.hom := M.reductive.smooth
  let : TopologicalSpace (rationalPoints M.group) := rationalPointTopology k M.group.X
  have : SecondCountableTopology (rationalPoints M.group) := rationalPoint_secondCountableTopology k _
  exact M.topology.homeomorph.symm.isEmbedding.secondCountableTopology

theorem RootData.reflection_square (i : Fin R.count) (hinj : Function.Injective R.action) :
    R.reflection i * R.reflection i = 1 := by
  apply hinj
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  change R.actLattice _ x.toAdd = R.actLattice _ x.toAdd
  rw [R.actLattice_mul, R.actLattice_one, R.actLattice_reflection]
  have he : R.root i (R.actLattice (R.reflection i) x.toAdd) = -R.root i x.toAdd :=
    R.root_reflection i _
  rw [he, R.actLattice_reflection, neg_smul]
  abel

open BorelData
variable {M : RationalBorelModel k B}

section Centralizer

open _root_.AlgebraicGeometry _root_.CategoryTheory Langlands.GroupScheme
open scoped _root_.CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The rational centralizer of the Borel torus lies in that torus, since it
centralizes the maximal split torus. -/
theorem RationalRootModel.centralizer_le_torus (D : RationalRootModel M R) :
    Langlands.Group.RelativeWeyl.centralizer B.borel.M ≤ B.borel.M := by
  let : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
  let : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono
  have : Infinite k := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField k
  let a := D.splitInclusion
  let j := M.torusToBorel ≫ M.borelMap
  let P := (rationalPoints.map j).range
  let S := (SubgroupFunctor.range a).carrier (Over.mk (𝟙 _))
  have hSP : S ≤ P := by
    rintro _ ⟨x, rfl⟩
    exact ⟨rationalPoints.map D.splitToTorus x, by
      change (x ≫ D.splitToTorus.hom.hom) ≫ j.hom.hom = x ≫ a.hom.hom
      simp only [a, j, Grp.comp_hom_hom, Category.assoc]⟩
  have hP : centralizerPoints a = P := by
    rw [← torusCentralizer_carrier_base, ← D.torusCentralizer_splitInclusion.2]
    rfl
  have hZ : centralizerPoints a = Subgroup.centralizer (S : Set (rationalPoints M.group)) :=
    (normalizerPointsInfiniteField k M.group M.reductive D.split a
      D.isMaximalSplitTorus_splitInclusion.1).2
  rw [← M.torus_eq]
  intro x hx
  refine ⟨M.points.symm x, ?_, M.points.apply_symm_apply x⟩
  change M.points.symm x ∈ P
  rw [← hP, hZ]
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  have he := Subgroup.mem_centralizer_iff.mp hx (M.points y) ⟨y, hSP hy, rfl⟩
  apply M.points.injective
  simpa only [M.points.map_mul, M.points.apply_symm_apply] using he

theorem RationalRootModel.ratio_mem (D : RationalRootModel M R)
    {n s : B.WeylRepresentative} (h : n.classOf = s.classOf) :
    (n.element : G)⁻¹ * s.element ∈ B.borel.M := by
  unfold WeylRepresentative.classOf at h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  exact D.centralizer_le_torus h

end Centralizer

end Langlands.BaseChange.Unitary.PrincipalSeries
