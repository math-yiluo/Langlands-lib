import Langlands.Representation.RealReductive.SphericalXiZeroMinorStatement
import Langlands.Representation.RealReductive.SphericalXiAdjointDeterminantProof
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Module Langlands.RealReductive.AdjointEnd
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

namespace ZeroMinor
variable {L V : Type u} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private lemma exchange (A : V →ₗ[ℂ] L) (B : L →ₗ[ℂ] V) :
    LinearMap.det (1 + A.comp B) = LinearMap.det (1 + B.comp A) := by
  let a := finBasis ℂ L
  let b := finBasis ℂ V
  rw [← LinearMap.det_toMatrix a, ← LinearMap.det_toMatrix b, map_add, map_add,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp a b a,
    LinearMap.toMatrix_comp b a b, Matrix.det_one_add_mul_comm]

private noncomputable def extend (i : L →ₗ[ℂ] V) (r : V →ₗ[ℂ] L) :
    Module.End ℂ L →ₗ[ℂ] Module.End ℂ V :=
  (i.compRight ℂ).comp (r.lcomp ℂ L)

private lemma transfer (i : L →ₗ[ℂ] V) (r : V →ₗ[ℂ] L) (hr : r.comp i = LinearMap.id)
    (M : Module.End ℂ V) (N : Module.End ℂ L) (hi : ∀ x, M (i x) = i (N x))
    (P H : Module.End ℂ L) (K T : (Module.End ℂ L)ˣ) (ht : K.val * T.val = N * K.val) :
    LinearMap.det (1 + (H * T.val - 1) * P) =
      LinearMap.det (1 - extend i r (K.val * P * (K⁻¹).val) +
        extend i r (K.val * P * (H * (K⁻¹).val)) * M) := by
  let A := (H * (K⁻¹).val).comp (r.comp M) - (K⁻¹).val.comp r
  let B := i.comp (K.val * P)
  have hri (x : L) : r (i x) = x := DFunLike.congr_fun hr x
  have hk (x : L) : (K⁻¹).val (K.val x) = x :=
    DFunLike.congr_fun (show (K⁻¹).val * K.val = 1 from K.inv_val) x
  have hkt (x : L) : N (K.val x) = K.val (T.val x) := DFunLike.congr_fun ht.symm x
  have hAB : (H * T.val - 1) * P = A.comp B := by
    ext x
    simp only [A, B, LinearMap.comp_apply, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply, hi, hri, hkt, hk]
  rw [hAB, exchange, sub_eq_add_neg, add_assoc]
  congr 2
  ext x
  simp only [A, B, LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
    LinearMap.add_apply, LinearMap.neg_apply, Module.End.mul_apply]
  rw [sub_eq_neg_add]
  rfl

end ZeroMinor

open ZeroMinor

set_option maxHeartbeats 800000 in
theorem sphericalXiZeroMinor
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : SphericalXiZeroMinorStatement R := by
  intro h d
  dsimp only
  intro P S U hS hU
  let E := Module.End ℂ (R.zeroReductive h).complexLieAlgebra
  let i := R.complexZeroLieInclusion h
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (R.complexZeroLieInclusion_injective h))
  let a := finBasis ℝ R.lieAlgebra
  let b := a.baseChange ℂ
  let m := (LinearMap.toMatrix b b).toLinearMap.comp (extend i r)
  let F := fun K : Eˣ => 1 - m (K.val * P * (K⁻¹).val)
  let Q := fun y : Eˣ × E => m (y.1.val * P * (y.2 * (y.1⁻¹).val))
  have hm := m.continuous_of_finiteDimensional
  have hF : Continuous F := continuous_const.sub (hm.comp (by unfold E; fun_prop))
  have hQ : Continuous Q := hm.comp (by unfold E; fun_prop)
  obtain ⟨C, k, hC, hbound⟩ := sphericalXiAdjointDeterminant R d _ a _
    ((hS.image hF).union ((hS.prod hU).image hQ))
  refine ⟨C, k, hC, fun g K hK H hH T ht => ?_⟩
  let M := (R.complexAdjointUnits g).val
  have hM : LinearMap.toMatrix b b M =
      (LinearMap.toMatrix a a (R.adjoint g).toLinearMap).map Complex.ofReal := by
    change LinearMap.toMatrix (a.baseChange ℂ) (a.baseChange ℂ)
      ((R.adjoint g).toLinearMap.baseChange ℂ) = _
    ext j l
    simp [LinearMap.toMatrix_apply, ← Algebra.algebraMap_eq_smul_one]
  rw [transfer i r hr M ((R.zeroReductive h).complexAdjointUnits g).val
      (R.complexAdjoint_complexZeroLieInclusion h g) P H K T (congrArg Units.val ht),
    ← LinearMap.det_toMatrix b, map_add, map_sub, LinearMap.toMatrix_one,
    LinearMap.toMatrix_mul, hM]
  exact hbound g g.property (F K) (Or.inl ⟨K, hK, rfl⟩) (Q (K, H))
    (Or.inr ⟨(K, H), ⟨hK, hH⟩, rfl⟩)

end Langlands.RealReductive
