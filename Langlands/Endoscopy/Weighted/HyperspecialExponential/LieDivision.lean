import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieFibre

/-! # Uniformizers and the reduction of model tangents -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj Pointwise TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme GroupScheme.Lie

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {M : IntegralModel R K G} {π : R}

/-- A power of any fixed uniformizer clears the denominator of a generic tangent. -/
theorem exists_pow_mem (hM : M.IsSmooth) (hπ : Irreducible π) (X : GenericLie R G) :
    ∃ m : ℕ, π ^ m • X ∈ M.lieLattice := by
  obtain ⟨t, rfl⟩ := (IntegralModel.lieBaseChangeEquiv hM).surjective X
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m + n, ?_⟩
    rw [map_add, smul_add]
    apply Submodule.add_mem
    · rw [add_comm, pow_add, mul_smul]
      exact M.lieLattice.smul_mem _ hm
    · rw [pow_add, mul_smul]
      exact M.lieLattice.smul_mem _ hn
  | tmul a x =>
    obtain ⟨⟨b, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors R) a
    change a * algebraMap R K d.val = algebraMap R K b at hd
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (nonZeroDivisors.coe_ne_zero d) hπ
    have he : algebraMap R K (π ^ m) * a = algebraMap R K (b * u.val) := by
      rw [← hu, map_mul, map_mul, ← hd, mul_comm _ a, mul_assoc]
    refine ⟨m, ?_⟩
    rw [IntegralModel.lieBaseChangeEquiv_tmul, GenericLie.smul_def, ← mul_smul, he,
      ← GenericLie.smul_def]
    exact M.lieLattice.smul_mem _ (show M.lieMap x ∈ M.lieLattice from ⟨x, rfl⟩)

/-- A nonunit vanishes even after passing to the algebraic closure of the residue field. -/
theorem nonunit_vanishes (r : R) (hr : ¬ IsUnit r) :
    algebraMap R (AlgebraicClosure (ResidueField R)) r = 0 := by
  rw [IsScalarTower.algebraMap_apply R (ResidueField R),
    show algebraMap R (ResidueField R) r = 0 from (residue_eq_zero_iff r).mpr hr, map_zero]

/-- Vanishing of the matrix in the geometric special fibre allows division of
an integral tangent by a uniformizer. -/
theorem divisible_of_matrix_zero (hM : M.IsSmooth) (hπ : Irreducible π)
    {n : ℕ} (ρ : MatrixRepresentation M.group (Fin n)) (hρ : Mono ρ.hom.hom)
    (x : M.LieModule) (hz : (algebraMap R (AlgebraicClosure (ResidueField R))).mapMatrix
      (ρ.kernelDifferential (CommRingCat.of R) x) = 0) : ∃ y : M.LieModule, π • y = x := by
  let k := ResidueField R
  let L := AlgebraicClosure k
  have hk : (algebraMap R k).mapMatrix (ρ.kernelDifferential (CommRingCat.of R) x) = 0 := by
    ext i j
    apply (algebraMap k L).injective
    change algebraMap k L (algebraMap R k _) = algebraMap k L 0
    rw [← IsScalarTower.algebraMap_apply, map_zero]
    exact congrFun (congrFun hz i) j
  have he : lieKernelMapLinear M.group (Algebra.ofId R k) x = 0 := by
    have hinj : Function.Injective (ρ.kernelDifferential k) := fun _ _ h =>
      Additive.toMul.injective (ρ.tangentMatrix_injective hρ k h)
    apply hinj
    rw [map_zero]
    exact (ρ.tangentMatrix_naturality (Algebra.ofId R k) x.toMul).trans hk
  have hx : x ∈ LinearMap.ker M.lieReduction := by
    rw [LinearMap.mem_ker, IntegralModel.lieReduction_apply, he, map_zero]
  rw [IntegralModel.ker_lieReduction hM, hπ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, _, hy⟩ := hx
  exact ⟨y, hy⟩

end Langlands.Endoscopy.Weighted.IntegralExponential
