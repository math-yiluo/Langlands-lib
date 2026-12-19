import Langlands.GroupScheme.Absolute.RegularCocharacterSolvable
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.Absolute.BorelContaining
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Cartan.StructureProof
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.SmoothProof
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.SplitReflection

/-! # A Borel subgroup containing the nonnegative weights of a generic cocharacter -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace AutomorphismStableBorel

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

/-- If `i : B ⟶ G` represents a subgroup functor `F` and the points of `B` over `U` form a
solvable group, so do the points of `F` over `U`. -/
theorem isSolvable_carrier_of_isRepresentedBy {G B : GroupScheme (Spec (CommRingCat.of k))}
    {F : SubgroupFunctor G} {i : B ⟶ G} (hi : F.IsRepresentedBy i)
    (U : Over (Spec (CommRingCat.of k))) [Group.IsSolvable (U ⟶ B.X)] :
    Group.IsSolvable (F.carrier U) := by
  have hmem : ∀ x : U ⟶ B.X, x ≫ i.hom.hom ∈ F.carrier U := by
    intro x
    rw [← hi.2]
    exact ⟨x, rfl⟩
  let f : (U ⟶ B.X) →* F.carrier U :=
    { toFun := fun x => ⟨x ≫ i.hom.hom, hmem x⟩
      map_one' := Subtype.ext (MonObj.one_comp _)
      map_mul' := fun x y => Subtype.ext (MonObj.mul_comp _ _ _) }
  refine Group.isSolvable_of_surjective (f := f) fun y => ?_
  have hy : (y : U ⟶ G.X) ∈ (SubgroupFunctor.range i).carrier U := by
    rw [hi.2]
    exact y.2
  obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.1 hy
  exact ⟨x, Subtype.ext hx⟩

/-- The points over `Spec k̄` of a solvable group scheme over `k` form a solvable group. -/
theorem isSolvable_points_of_isSolvableGroupScheme {H : GroupScheme (Spec (CommRingCat.of k))}
    (h : IsSolvableGroupScheme H) : Group.IsSolvable (algebraicClosurePoint k ⟶ H.X) := by
  unfold IsSolvableGroupScheme at h
  exact Group.isSolvable_of_surjective (f := (baseChangePointsEquiv (toAlgebraicClosure k) H
      (Over.mk (𝟙 (Spec (CommRingCat.of (AlgebraicClosure k)))))).toMonoidHom)
    (baseChangePointsEquiv (toAlgebraicClosure k) _ _).surjective

/-- **A Borel subgroup adapted to a generic cocharacter.** Let `G` be a smooth connected affine
group over an algebraically closed field. There are a split maximal torus `t ≫ iB : T ⟶ G`
factoring through a Borel subgroup `iB : B ⟶ G` and a cocharacter `ν` of `T` such that every
weight space of `ν` on `Lie(G)` with nonnegative weight lies in `diB(Lie(B))`. -/
theorem exists_isBorelSubgroup_weightSpace_nonneg_le [IsAlgClosed k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace G.X.left] :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (B : GroupScheme (Spec (CommRingCat.of k)))
      (iB : B ⟶ G) (t : T.toGrp ⟶ B) (ν : cocharacterLattice T),
      IsSplitTorus T.toGrp ∧ IsMaximalTorus (t ≫ iB) ∧ IsBorelSubgroup iB ∧
      ∃ _ : IsAffineHom B.X.hom, ∀ n : ℕ, weightSpace (CommGroupScheme.groupHom ν ≫ t ≫ iB) (Gm.powerHom _ (n : ℤ)) ≤
        LinearMap.range (Lie.targetMapLinear iB k) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨T, j, hj⟩ := TorusExistence.exists_isMaximalTorus G
  have hT := hj.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  let ν := genericCocharacterOfIsSplitTorus hT j
  have hν := genericCocharacterOfIsSplitTorus_spec hT j
  let χ := CommGroupScheme.groupHom ν ≫ j
  have hZ : Dynamic.centralizer χ = torusCentralizer j :=
    IsSplitTorus.dynamicCentralizer_eq_torusCentralizer hT j ν hν
  let P := Dynamic.Affine.parabolicScheme χ
  let iP : P ⟶ G := Dynamic.Affine.parabolicHom χ
  have hPrep : (Dynamic.parabolic χ).IsRepresentedBy iP :=
    Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hPc : IsClosedSubgroup iP := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  have : IsAffineHom P.X.hom := hPc.isAffineHom
  have : Smooth P.X.hom := (dynamicSmooth k G χ P iP).1 hPrep
  have : ConnectedSpace P.X.left := ((dynamicConnected k G χ P iP).2 inferInstance).1 hPrep
  obtain ⟨C, iC, hC, hCrep⟩ := exists_isCartanSubgroup_of_isMaximalTorus hj
  have hCn := (cartanStructure k G C iC hC).2.2
  have := isSolvable_points_of_isSolvableGroupScheme hCn.isSolvableGroupScheme
  have hPs : IsSolvableGroupScheme P :=
    isSolvableGroupScheme_of_isRepresentedBy_parabolic χ hPrep (by
      rw [hZ]
      exact isSolvable_carrier_of_isRepresentedBy hCrep _)
  obtain ⟨B, iB, f, hiB, hf⟩ := BorelExistence.exists_isBorelSubgroup_containing iP
    ⟨hPc, inferInstance, inferInstance, hPs⟩
  have hjP : SubgroupFunctor.range j ≤ Dynamic.parabolic χ :=
    (range_le_torusCentralizer j).trans (hZ ▸ Dynamic.centralizer_le_parabolic χ)
  let tP := hPrep.factorHom j hjP
  have htP : tP ≫ iP = j := hPrep.factorHom_comp j hjP
  have hcomp : (tP ≫ f) ≫ iB = j := by rw [Category.assoc, hf, htP]
  have : IsAffineHom B.X.hom := hiB.isClosedSubgroup.isAffineHom
  refine ⟨T, B, iB, tP ≫ f, ν, hT, hcomp ▸ hj, hiB, this, fun n X hX => ?_⟩
  have hX' : X ∈ ⨆ m : ℕ, weightSpace χ (Gm.powerHom _ (m : ℤ)) := by
    rw [hcomp] at hX
    exact Submodule.mem_iSup_of_mem n hX
  have hmem := ((dynamicLie k G χ (Additive.toMul X)).2.1).2 hX'
  rw [← hPrep.2] at hmem
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.1 hmem
  have := hPrep.1
  have hyk : y ∈ lieKernel P k :=
    (Lie.mem_lieKernel_comp_hom_iff iP y).1 (by rw [hy]; exact (Additive.toMul X).property)
  refine ⟨Lie.targetMapLinear f k (Additive.ofMul ⟨y, hyk⟩), ?_⟩
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, hf]
  exact Additive.toMul.injective (Subtype.ext hy)

end AutomorphismStableBorel

end Langlands.GroupScheme
