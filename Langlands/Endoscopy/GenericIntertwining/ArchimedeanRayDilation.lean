import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayVectors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCartanBases

/-! # Dilating weight bases by a common scalar on each ray -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Module

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P T : ParabolicPair R} (B : RootBases S) (f : Dual ℝ S.splitPart → ℝˣ)

namespace RootBases

/-- Multiply all basis vectors whose weights lie on the same ray by one unit. -/
def dilate : RootBases S where
  basis β := (B.basis β).unitsSMul fun _ => f (S.rootRay β)

theorem dilate_vector (i : Index S) :
    (B.dilate f).vector i = (f (S.rootRay i.1) : ℝ) • B.vector i := by
  simp only [vector, dilate, Basis.unitsSMul_apply, Units.smul_def, SetLike.val_smul]

theorem cartanPaired_dilate (hB : B.CartanPaired) (hf : ∀ α, f (-α) = f α) :
    (B.dilate f).CartanPaired := by
  intro i hi
  obtain ⟨j,hj⟩ := hB i hi
  have he : j.1 = -i.1 := by
    by_contra hn
    have hm : B.vector j ∈ S.rootSpace (-i.1) := by
      rw [hj]
      exact neg_mem (S.dagger_mem_rootSpace (B.basis i.1 i.2).property)
    exact B.independent.ne_zero j (Submodule.disjoint_def.mp
      (S.iSupIndep_rootSpace.pairwiseDisjoint hn) _ (B.basis j.1 j.2).property hm)
  have hneg : S.rootRay (-i.1) = -S.rootRay i.1 := by simp [ParabolicPair.rootRay]
  refine ⟨j, ?_⟩
  rw [dilate_vector, dilate_vector, hj, he, hneg, hf, map_smul R.dagger.linear, smul_neg]

theorem ray_of_mem (i : Index S) {α : Dual ℝ S.splitPart} (h : B.vector i ∈ S.raySpace α) :
    S.rootRay i.1 = α := by
  by_contra hn
  have hi : i.1 ∉ (S.rayRoots α : Set (Dual ℝ S.splitPart)) := fun h => hn (S.mem_rayRoots.mp h).2
  exact B.independent.ne_zero i (Submodule.disjoint_def.mp
    (S.iSupIndep_rootSpace.disjoint_biSup hi) _ (B.basis i.1 i.2).property h)

theorem dilate_inversion (b : WeylLift S T) (w : WeylLift P T) {α : Dual ℝ S.splitPart}
    (h : w.reverseSpace.map (R.ad b.rep⁻¹) = S.raySpace α) (i : Fin (finrank ℝ w.reverseSpace)) :
    (f α : ℝ) • B.inversionBasis b w i ∈ Set.range ((B.dilate f).inversionBasis b w) := by
  obtain ⟨j,hj⟩ := (B.mem_inversionBasis b w _).mp (Set.mem_range_self i)
  have hm : B.vector j ∈ S.raySpace α := by
    rw [← h]
    refine ⟨_,(B.inversionBasis b w i).property,?_⟩
    rw [← hj, ← R.ad_mul, inv_mul_cancel, R.ad_one]
  apply ((B.dilate f).mem_inversionBasis b w _).mpr
  refine ⟨j,?_⟩
  rw [dilate_vector, B.ray_of_mem j hm, map_smul, hj]
  rfl

end RootBases

theorem SplitRadical.dilate_mem {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
    {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (b : WeylLift S (P.refinement Q)) (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep)
    {α : Dual ℝ S.splitPart} (h : w.ambient.reverseSpace.map (R.ad b.rep⁻¹) = S.raySpace α)
    {n : ℕ} (hn : finrank ℝ F = n) (i : Fin n) :
    SplitRadical.targetChart ι b (sl2Upper ((f α : ℝ) • p.basisParam B b hQ hw hn i)) ∈
      (B.dilate f).rayBasisExp (S.raySpace α) := by
  rw [← h, RootBases.rayBasisExp_inversion]
  let e := finCongr ((p.integrationCoord hQ hw).finrank_eq.symm.trans hn).symm
  obtain ⟨j,hj⟩ := B.dilate_inversion f b w.ambient h (e i)
  refine ⟨j,?_⟩
  change MulAut.conj b.rep⁻¹ ((w.ambient.reverseExpHomeomorph
      ((B.dilate f).inversionBasis b w.ambient j)).val : G) = MulAut.conj b.rep⁻¹ (ι (sl2Upper _) : G)
  rw [hj, ← p.exp_integrationCoord hQ hw, map_smul (p.integrationCoord hQ hw)]
  simp only [basisParam, Function.comp_apply, LinearEquiv.apply_symm_apply, e]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
