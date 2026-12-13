import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer
import Langlands.Representation.RealReductive.EllipticCartanRoots
import Langlands.Representation.RealReductive.ExteriorCartanInvolution
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter

/-! # Fixed polar directions on an elliptic Cartan -/

set_option autoImplicit false
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (h →ₗ[ℝ] ℂ)}

local notation "L" => R.complexLieAlgebra

private theorem antiPart_mem_span_pSpace (Y : L) :
    Y - R.complexLieCartan Y ∈ Submodule.span ℂ
      (Set.range fun X : R.pSpace => (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) := by
  induction Y using TensorProduct.inductionOn with
  | add Y Z hY hZ => rw [map_add, add_sub_add_comm]; exact add_mem hY hZ
  | tmul c Y =>
    have hp : Y - R.lieCartan Y ∈ R.pSpace := by
      rw [R.mem_pSpace, AddSubgroupClass.coe_sub, R.coe_lieCartan, map_sub, map_neg,
        R.dagger.apply_apply]
      abel
    rw [complexLieCartan_tmul, ← TensorProduct.tmul_sub, TensorProduct.tmul_eq_smul_one_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hp⟩, rfl⟩)

private theorem fixed_rootVector_of_noncompact_regular (hh : R.IsEllipticCartan h)
    (hP : R.IsCartanPositiveSystem h P) (b : R.cartanSubgroup h)
    (hb : ∀ α ∈ P, R.IsNoncompactImaginaryCartanRoot h α →
      (R.cartanRootCharacter h α b : ℂ) ≠ 1)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) (he : (R.cartanRootCharacter h α b : ℂ) = 1)
    {Y : L} (hY : Y ∈ R.cartanRootSpace h α) : R.complexLieCartan Y = Y := by
  have hθ : R.complexLieCartan Y ∈ R.cartanRootSpace h α := by
    apply (R.mem_cartanRootSpace h).mpr
    intro Z
    have hs : (Z : R.lieAlgebra) - R.lieCartan Z ∈ R.lieSplitComponent := by
      rw [← inf_pSpace_eq_lieSplitComponent hh]
      refine ⟨h.sub_mem Z.2 (lieCartan_mem_of_isThetaStableCartan hh.1 Z.2), ?_⟩
      change (Z : R.lieAlgebra) - R.lieCartan Z ∈ R.pSpace
      rw [R.mem_pSpace, AddSubgroupClass.coe_sub, R.coe_lieCartan, map_sub, map_neg,
        R.dagger.apply_apply]
      abel
    have hbr := R.lie_tmul_eq_zero_of_mem_lieSplitComponent hs 1 (R.complexLieCartan Y)
    rw [TensorProduct.tmul_sub, sub_lie, sub_eq_zero] at hbr
    rw [hbr, ← complexLieCartan_tmul, ← LieEquiv.map_lie, (R.mem_cartanRootSpace h).mp hY Z,
      map_smul]
  by_contra hn
  have hnα : R.IsNoncompactImaginaryCartanRoot h α := by
    refine ⟨isImaginaryCartanRoot_of_isEllipticCartan hh hα, ?_⟩
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (R.finrank_cartanRootSpace_eq_one hh.1 hα)
      ((R.cartanRootSpace h α).sub_mem hY hθ) (sub_ne_zero.mpr (Ne.symm hn))]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (antiPart_mem_span_pSpace Y)
  rcases (hP.1 α).mp hα with ha | ha
  · exact hb _ ha hnα he
  · apply hb _ ha (hnα.neg hP)
    rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh.1),
      Units.val_inv_eq_inv_val, he, inv_one]

set_option maxHeartbeats 850000 in
/-- A noncompact-regular element of an elliptic Cartan fixes no nonzero polar
vector in the Lie algebra of the norm-one group. -/
theorem eq_zero_of_fixed_ellipticCartan (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    (hP : R.IsCartanPositiveSystem h P) (b : R.cartanSubgroup h)
    (hb : ∀ α ∈ P, R.IsNoncompactImaginaryCartanRoot h α →
      (R.cartanRootCharacter h α b : ℂ) ≠ 1)
    {X : R.lieAlgebra} (hp : X ∈ R.pSpace) (h0 : X ∈ R.lieZeroGroup)
    (hX : R.adjoint (b : G) X = X) : X = 0 := by
  classical
  obtain ⟨B⟩ := (R.isSplitCartan_complexified splitCartanOfReductive h hh.1.1).nonempty_weightBasis
  let e := (complexifiedLieSubalgebraEquiv h).toLinearEquiv
  let β (i : Fin B.n) : h →ₗ[ℝ] ℂ :=
    ((B.w i).comp e.toLinearMap).restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ h 1
  have hroot (i : Fin B.n) : B.b i ∈ R.cartanRootSpace h (β i) := by
    apply (R.mem_cartanRootSpace h).mpr
    intro Y
    exact (LieModule.mem_weightSpace _ _).mp (B.mem i) (e (1 ⊗ₜ[ℝ] Y))
  have hβ (i : Fin B.n) (hi : β i ≠ 0) : R.IsCartanRoot h (β i) :=
    ⟨hi, fun h => B.b.ne_zero i (by simpa [h] using hroot i)⟩
  let c (i : Fin B.n) : ℂ := if β i = 0 then 1 else R.cartanRootCharacter h (β i) b
  have hdiag (i : Fin B.n) : R.complexAdjoint (b : G) (B.b i) = c i • B.b i := by
    by_cases hi : β i = 0
    · simpa only [c, ite_eq_left hi, one_smul] using
        complexAdjoint_eq_self_of_mem_zeroRootSpace hh.1.1 b (hi ▸ hroot i)
    · simpa only [c, ite_eq_right hi] using
        complexAdjoint_eq_cartanRootCharacter_smul hh.1 (hβ i hi) b (hroot i)
  let x : L := (1 : ℂ) ⊗ₜ[ℝ] X
  have hxf : R.complexAdjoint (b : G) x = x := by rw [show x = _ from rfl, R.complexAdjoint_tmul, hX]
  let hre := R.complexLieAlgebraCoefficient Complex.reLm
  let W := h.toSubmodule ⊔ R.realKAlgebra.toSubmodule
  have hterm (i : Fin B.n) : hre (B.b.repr x i • B.b i) ∈ W := by
    by_cases hz : B.b.repr x i = 0
    · simp [hz]
    have hcoord : (B.b.coord i).comp (R.complexAdjoint (b : G)).toLinearEquiv.toLinearMap =
        c i • (B.b.coord i) := by
      apply B.b.ext
      intro j
      change B.b.coord i (R.complexAdjoint (b : G) (B.b j)) = _
      rw [hdiag j, map_smul]
      by_cases hj : j = i
      · subst j
        rfl
      · simp [Module.Basis.coord_apply, Ne.symm hj]
    have hce := LinearMap.congr_fun hcoord x
    change B.b.repr (R.complexAdjoint (b : G) x) i = c i * B.b.repr x i at hce
    rw [hxf] at hce
    have hci : c i = 1 := mul_right_cancel₀ hz ((hce.symm).trans (one_mul _).symm)
    by_cases hi : β i = 0
    · have hZ := (R.cartanRootSpace h 0).smul_mem (B.b.repr x i) (hi ▸ hroot i)
      obtain ⟨U, V, hUV⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh.1.1 hZ
      have he : hre (B.b.repr x i • B.b i) = (U : R.lieAlgebra) := by
        rw [hUV]
        simp [hre]
      rw [he]
      exact (le_sup_left : h.toSubmodule ≤ W) U.property
    · have hχ : (R.cartanRootCharacter h (β i) b : ℂ) = 1 := by simpa [c, hi] using hci
      have ht := fixed_rootVector_of_noncompact_regular hh hP b hb (hβ i hi) hχ
        ((R.cartanRootSpace h (β i)).smul_mem (B.b.repr x i) (hroot i))
      apply (le_sup_right : R.realKAlgebra.toSubmodule ≤ W)
      apply R.mem_realKAlgebra_iff_lieCartan.mpr
      obtain ⟨U, V, hUV⟩ := R.exists_eq_one_tmul_add_I_tmul (B.b.repr x i • B.b i)
      rw [hUV] at ht ⊢
      simpa [hre] using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) ht
  have hsum : ∑ i, hre (B.b.repr x i • B.b i) ∈ W := Submodule.sum_mem _ (fun i _ => hterm i)
  rw [← map_sum, B.b.sum_repr] at hsum
  have hw : X ∈ W := by simpa [x, hre] using hsum
  obtain ⟨Y, hY, Z, hZ, he⟩ := Submodule.mem_sup.mp hw
  have hY0 : Y ∈ R.lieZeroGroup := by
    rw [show Y = X - Z by rw [← he, add_sub_cancel_right]]
    exact R.lieZeroGroup.sub_mem h0 (R.realKAlgebra_le_lieZeroGroup hZ)
  have hk : X ∈ R.realKAlgebra := he ▸ R.realKAlgebra.add_mem
    (R.mem_realKAlgebra_of_mem_lieZeroGroup hI hh hY hY0) hZ
  exact Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint X hk hp

end Langlands.RealReductive.RealReductiveGroup
