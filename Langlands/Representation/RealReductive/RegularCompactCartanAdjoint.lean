import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
import Langlands.Representation.RealReductive.CompactCartanSplitCenter

noncomputable section

open Module Polynomial Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- A compact Cartan subgroup maps into the Cartan subgroup of the norm-one group. -/
def compactCartanInclusion (h𝔱 : R.IsCompactCartan 𝔱) :
    R.compactCartanSubgroup 𝔱 →* R.cartanSubgroup 𝔱 where
  toFun b := ⟨⟨b, R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
    (R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱) b.property.1⟩,
    R.mem_cartanSubgroup.mpr b.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The order at zero of the adjoint-difference characteristic polynomial at a regular
point is at most the Lie algebra rank. -/
theorem natTrailingDegree_adjointDifference_le_rank_of_isRegular {g : G}
    (hg : R.IsRegular g) :
    (R.adjointDifference g).charpoly.natTrailingDegree ≤ LieAlgebra.rank ℝ R.lieAlgebra := by
  classical
  obtain ⟨X, hX⟩ := R.dense_lieRegularSet.nonempty
  obtain ⟨t, ht⟩ := (R.eventually_charpoly_adjointDifference_natTrailingDegree_eq_rank hX).exists
  have hw : ∃ a ∈ connectedComponent (1 : G),
      R.weylDiscriminantCoefficients a (LieAlgebra.rank ℝ R.lieAlgebra) ≠ 0 := by
    refine ⟨R.exp (t • X), R.exp_mem_connectedComponent_one _, ?_⟩
    rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference, ← ht]
    exact mt trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero
  unfold IsRegular weylDiscriminant at hg
  rw [R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference] at hg
  exact (natTrailingDegree_le_of_ne_zero hg).trans (Nat.find_min' _ hw)

/-- A Cartan subalgebra pointwise fixed by the adjoint action of a regular element is its
entire fixed Lie subalgebra. -/
theorem fixedSubalgebra_eq_of_isRegular_of_adjoint_fixes {g : G}
    (hg : R.IsRegular g) (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (hfix : ∀ X ∈ 𝔱, R.adjoint g X = X) : R.fixedSubalgebra g = 𝔱 := by
  let T : End ℝ R.lieAlgebra := R.adjointDifference g
  have hle : 𝔱 ≤ R.fixedSubalgebra g := fun X hX => R.mem_fixedSubalgebra.mpr (hfix X hX)
  have heig : (R.fixedSubalgebra g).toSubmodule ≤ T.maxGenEigenspace 0 := by
    rw [← R.ker_adjointDifference]
    change LinearMap.ker T ≤ T.maxGenEigenspace 0
    rw [← End.eigenspace_zero]
    exact End.eigenspace_le_maxGenEigenspace
  have hdim : finrank ℝ (R.fixedSubalgebra g) ≤ finrank ℝ 𝔱 := by
    rw [R.finrank_cartan_eq_rank h𝔱]
    have hb := Submodule.finrank_mono heig
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq] at hb
    exact hb.trans (R.natTrailingDegree_adjointDifference_le_rank_of_isRegular hg)
  have heq : 𝔱.toSubmodule = (R.fixedSubalgebra g).toSubmodule :=
    Submodule.eq_of_le_of_finrank_le hle hdim
  refine le_antisymm (fun X hX => ?_) hle
  change X ∈ 𝔱.toSubmodule
  rwa [heq]

/-- A vector in the complexified Cartan is fixed whenever the real Cartan is fixed. -/
theorem complexAdjoint_fixes_complexCartan {g : G}
    (hfix : ∀ X ∈ 𝔱, R.adjoint g X = X) (X : R.complexCartanSubalgebra 𝔱) :
    R.complexAdjoint g X.val = X.val := by
  let j := (R.complexCartanSubalgebra 𝔱).incl.toLinearMap
  have he : (R.complexAdjoint g).toLinearMap.comp j = j := by
    apply R.complexCartan_ext
    intro Y
    change R.complexAdjoint g (R.complexCartanOne Y).val = (R.complexCartanOne Y).val
    rw [R.coe_complexCartanOne, R.complexAdjoint_tmul, hfix Y Y.property]
  exact LinearMap.congr_fun he X

/-- The complexified fixed vectors at a regular element fixing a Cartan are precisely the
complexification of that Cartan. -/
theorem complexAdjoint_fixed_iff_mem_complexCartan {g : G}
    (hg : R.IsRegular g) (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (hfix : ∀ X ∈ 𝔱, R.adjoint g X = X) (X : R.complexLieAlgebra) :
    R.complexAdjoint g X = X ↔ X ∈ R.complexCartanSubalgebra 𝔱 := by
  refine ⟨fun hX => ?_, fun hX => R.complexAdjoint_fixes_complexCartan hfix ⟨X, hX⟩⟩
  obtain ⟨U, V, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul X
  have hU : R.adjoint g U = U := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hX
  have hV : R.adjoint g V = V := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hX
  have he := R.fixedSubalgebra_eq_of_isRegular_of_adjoint_fixes hg h𝔱 hfix
  have hU𝔱 : U ∈ 𝔱 := he ▸ R.mem_fixedSubalgebra.mpr hU
  have hV𝔱 : V ∈ 𝔱 := he ▸ R.mem_fixedSubalgebra.mpr hV
  have hUℂ := (R.complexCartanOne ⟨U, hU𝔱⟩).property
  have hVℂ := (R.complexCartanOne ⟨V, hV𝔱⟩).property
  rw [R.coe_complexCartanOne] at hUℂ hVℂ
  rw [show Complex.I ⊗ₜ[ℝ] V = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] V) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  exact add_mem hUℂ (Submodule.smul_mem (R.complexCartanSubalgebra 𝔱).toSubmodule _ hVℂ)

/-- A root character has nontrivial value at a regular point of a θ-stable Cartan subgroup. -/
theorem cartanRootCharacter_ne_one_at_regular (h𝔱 : R.IsThetaStableCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔱 α) (b : R.cartanSubgroup 𝔱)
    (hb : R.IsRegular ((b : R.zeroGroup) : G)) : (R.cartanRootCharacter 𝔱 α b : ℂ) ≠ 1 := by
  intro h
  obtain ⟨X, hX, hX₀⟩ := (R.cartanRootSpace 𝔱 α).ne_bot_iff.mp hα.2
  have hXfix := complexAdjoint_eq_rootCharacter_smul h𝔱 hα b hX
  rw [h, one_smul] at hXfix
  have hX𝔱 := (R.complexAdjoint_fixed_iff_mem_complexCartan hb h𝔱.1
    (R.mem_cartanSubgroup.mp b.property) X).mp hXfix
  let := R.isLieAbelian_complexCartan h𝔱.1
  apply hα.1
  ext Y
  have hzero : ⁅(R.complexCartanOne Y).val, X⁆ = 0 := congrArg Subtype.val
    (trivial_lie_zero (R.complexCartanSubalgebra 𝔱) (R.complexCartanSubalgebra 𝔱)
      (R.complexCartanOne Y) ⟨X, hX𝔱⟩)
  rw [R.coe_complexCartanOne, (R.mem_cartanRootSpace 𝔱).mp hX Y] at hzero
  exact (smul_eq_zero.mp hzero).resolve_right hX₀

end Langlands.RealReductive.RealReductiveGroup
