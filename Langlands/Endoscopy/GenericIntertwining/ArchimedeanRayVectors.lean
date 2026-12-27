import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayVolume

/-! # Exponentials of the fixed basis vectors on a crossed ray -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup Module
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P T : ParabolicPair R}

namespace RootBases

/-- Exponentials of the fixed weight basis vectors lying in a prescribed subspace,
typically the root spaces on one ray. -/
def rayBasisExp (B : RootBases S) (V : Submodule ℝ 𝔸) : Set G :=
  {g | ∃ X : R.lieAlgebra, (X : 𝔸) ∈ Set.range B.vector ∧ (X : 𝔸) ∈ V ∧ R.exp X = g}

private theorem conjugate_exp (b : WeylLift S T) (w : WeylLift P T)
    (X : R.lieAlgebra) (Y : w.reverseSpace) (h : R.ad b.rep (X : 𝔸) = (Y : 𝔸)) :
    MulAut.conj b.rep⁻¹ ((w.reverseExpHomeomorph Y).val : G) = R.exp X := by
  have he : R.exp (R.adjoint b.rep X) = ((w.reverseExpHomeomorph Y).val : G) := by
    apply R.toUnits_injective
    rw [w.toUnits_reverseExpHomeomorph]
    apply Units.ext
    rw [coe_expUnit, R.coe_toUnits_exp, R.coe_adjoint_apply, ← R.ad_apply, h]
  rw [← he, R.exp_adjoint_eq, MulAut.conj_apply]
  group

theorem rayBasisExp_inversion (B : RootBases S) (b : WeylLift S T) (w : WeylLift P T) :
    B.rayBasisExp (w.reverseSpace.map (R.ad b.rep⁻¹)) = Set.range fun i =>
      MulAut.conj b.rep⁻¹ ((w.reverseExpHomeomorph (B.inversionBasis b w i)).val : G) := by
  ext g
  constructor
  · rintro ⟨X,⟨j,hj⟩,⟨Y,hY,hXY⟩,rfl⟩
    have h : R.ad b.rep (X : 𝔸) = Y := by rw [← hXY, ← R.ad_mul, mul_inv_cancel, R.ad_one]
    obtain ⟨i,hi⟩ := (B.mem_inversionBasis b w ⟨Y,hY⟩).mpr ⟨j, by rw [hj,h]⟩
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi]
    exact conjugate_exp b w X _ h
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := (B.mem_inversionBasis b w _).mp (Set.mem_range_self i)
    let X : R.lieAlgebra := ⟨B.vector j, (S.mem_rootSpace.mp (B.basis j.1 j.2).property).1⟩
    refine ⟨X,⟨j,rfl⟩,⟨_,(B.inversionBasis b w i).property,?_⟩,(conjugate_exp b w X _ hj).symm⟩
    rw [← hj, ← R.ad_mul, inv_mul_cancel, R.ad_one]

end RootBases

theorem WeylLift.raySpace_cross_neg (a : WeylLift S P) (b : WeylLift S T)
    {α : Dual ℝ S.splitPart} (ha : α ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α) :
    (a.ratio b).reverseSpace.map (R.ad b.rep⁻¹) = S.raySpace (-α) := by
  have hn : -α ∉ a.positiveDirections :=
    fun h => (a.directions_chamber.neg_mem (a.directions_chamber.subset ha)).mp h ha
  apply b.raySpace_cross a (α := -α)
  · rw [he]
    exact Set.mem_insert _ _
  · rw [he]
    ext x
    simp only [RootArrangement.cross, neg_neg, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    grind

namespace SplitRadical

variable {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
  (B : RootBases S) (b : WeylLift S (P.refinement Q))
  (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) {n : ℕ} (hn : finrank ℝ F = n)

include p hQ hw hn in
theorem rayBasisExp_eq :
    B.rayBasisExp (w.ambient.reverseSpace.map (R.ad b.rep⁻¹)) = Set.range fun i =>
      targetChart ι b (sl2Upper (p.basisParam B b hQ hw hn i)) := by
  rw [B.rayBasisExp_inversion]
  let e := finCongr ((p.integrationCoord hQ hw).finrank_eq.symm.trans hn).symm
  ext g
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    refine ⟨i, ?_⟩
    change MulAut.conj b.rep⁻¹ (ι (sl2Upper _) : G) = _
    rw [p.exp_basisParam B b hQ hw hn]
  · rintro ⟨i,rfl⟩
    refine ⟨e i, ?_⟩
    change _ = MulAut.conj b.rep⁻¹ (ι (sl2Upper _) : G)
    rw [p.exp_basisParam B b hQ hw hn]

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
