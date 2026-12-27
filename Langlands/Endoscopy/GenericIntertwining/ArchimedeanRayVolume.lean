import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitVolume

/-! # Recovering the fixed root basis from a split wall chart -/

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

/-- Exponentials of individual weight basis vectors in the original coordinates. -/
def RootBases.basisExp (B : RootBases S) : Set G :=
  {g | ∃ X : R.lieAlgebra, (X : 𝔸) ∈ Set.range B.vector ∧ R.exp X = g}

theorem RootBases.mem_basisExp (B : RootBases S) (b : WeylLift S T) (w : WeylLift P T)
    (i : Fin (finrank ℝ w.reverseSpace)) :
    MulAut.conj b.rep⁻¹ ((w.reverseExpHomeomorph (B.inversionBasis b w i)).val : G) ∈
      B.basisExp := by
  obtain ⟨j,hj⟩ := (B.mem_inversionBasis b w _).mp (Set.mem_range_self i)
  let X : R.lieAlgebra := ⟨B.vector j, (S.mem_rootSpace.mp (B.basis j.1 j.2).property).1⟩
  refine ⟨X, ⟨j,rfl⟩, ?_⟩
  have h : R.exp (R.adjoint b.rep X) =
      ((w.reverseExpHomeomorph (B.inversionBasis b w i)).val : G) := by
    apply R.toUnits_injective
    rw [w.toUnits_reverseExpHomeomorph]
    apply Units.ext
    rw [coe_expUnit, R.coe_toUnits_exp, R.coe_adjoint_apply, ← R.ad_apply]
    change _root_.NormedSpace.exp (R.ad b.rep (B.vector j)) = _
    rw [hj]
  rw [← h, R.exp_adjoint_eq, MulAut.conj_apply]
  group

namespace WeylLift

/-- The target inversion group transported to the original split component. -/
def targetUpper (b : WeylLift S T) (w : WeylLift P T) : Set G :=
  MulAut.conj b.rep⁻¹ '' R.expSet w.reverseSpace

/-- The opposite group transported by the same target label. -/
def targetLower (b : WeylLift S T) (w : WeylLift P T) : Set G :=
  MulAut.conj b.rep⁻¹ '' (MulAut.conj w.rep '' R.expSet w.inverseLift.reverseSpace)

theorem target_rays (a : WeylLift S P) (b : WeylLift S T)
    {α : Dual ℝ S.splitPart} (ha : α ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α) :
    b.targetUpper (a.ratio b) = S.rayExp (-α) ∧ b.targetLower (a.ratio b) = S.rayExp α := by
  refine ⟨a.rayExp_cross_neg b ha he, ?_⟩
  have hc : (fun x => MulAut.conj b.rep⁻¹ (MulAut.conj (a.ratio b).rep x)) =
      MulAut.conj a.rep⁻¹ := by
    funext x
    change b.rep⁻¹ * ((b.rep * a.rep⁻¹) * x * (b.rep * a.rep⁻¹)⁻¹) * (b.rep⁻¹)⁻¹ =
      a.rep⁻¹ * x * (a.rep⁻¹)⁻¹
    group
  rw [targetLower, ratio_inverse, Set.image_image, hc, a.rayExp_cross b ha he]

end WeylLift

namespace SplitRadical

variable {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
  (B : RootBases S) (b : WeylLift S (P.refinement Q))
  (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) {n : ℕ} (hn : finrank ℝ F = n)

/-- Split homomorphism in the original coordinates of the target label. -/
def targetChart (ι : SL2.G F →ₜ* P.zeroLeviSubgroup) (b : WeylLift S (P.refinement Q)) :
    SL2.G F →* G :=
  (MulAut.conj b.rep⁻¹).toMonoidHom.comp (P.zeroLeviSubgroup.subtype.comp ι.toMonoidHom)

include p hQ hw hn in
theorem basisParam_injective : Function.Injective (p.basisParam B b hQ hw hn) :=
  (p.integrationCoord hQ hw).symm.injective.comp
    ((B.inversionBasis b w.ambient).injective.comp (finCongr _).injective)

include p hQ hw hn in
theorem targetChart_basis (i : Fin n) :
    targetChart ι b (sl2Upper (p.basisParam B b hQ hw hn i)) ∈ B.basisExp := by
  change MulAut.conj b.rep⁻¹ (ι (sl2Upper _) : G) ∈ _
  rw [p.exp_basisParam B b hQ hw hn]
  exact B.mem_basisExp b w.ambient _

private theorem lower_upper (x : F) :
    sl2Lower x * sl2Weyl = sl2Weyl * sl2Upper (-x) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Upper, sl2Lower, sl2Weyl]

include p hQ hw in
theorem targetChart_images : RootImages (targetChart ι b) (b.targetUpper w.ambient)
    (b.targetLower w.ambient) := by
  apply RootImages.map _ (MulAut.conj b.rep⁻¹) (RootImages.conj _)
  rw [p.ambient_reverse hQ hw, p.ambient_reverse_inverse hQ hw]
  refine ⟨(p.images hQ hw).embedding, p.upper_range, ?_⟩
  have he (x : F) : (ι (sl2Lower x) : G) = MulAut.conj w.ambient.rep (ι (sl2Upper (-x)) : G) := by
    have hh := congrArg ι (lower_upper x)
    rw [map_mul, map_mul, hw] at hh
    change _ = (w.rep : G) * _ * (w.rep : G)⁻¹
    rw [← Subgroup.coe_mul, ← hh, Subgroup.coe_mul, mul_inv_cancel_right]
  rw [← p.upper_range]
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨-x,rfl⟩,(he x).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    have ht := he (-x)
    rw [neg_neg] at ht
    exact ⟨-x,ht⟩

include hw in
theorem targetChart_compact (hb : b.rep ∈ R.maximalCompact)
    (hc : w.ambient.rep ∈ R.maximalCompact) : targetChart ι b sl2Weyl ∈ R.maximalCompact := by
  change b.rep⁻¹ * (ι sl2Weyl : G) * (b.rep⁻¹)⁻¹ ∈ R.maximalCompact
  rw [hw, inv_inv]
  exact R.maximalCompact.mul_mem (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem hb) hc) hb

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
