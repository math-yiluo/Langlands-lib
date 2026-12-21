import Langlands.Endoscopy.Weighted.RegularToralSemisimple
import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.GroupScheme.Lie.FiniteDimensional
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # The adjoint endomorphism of a geometrically regular toral Lie vector at zero: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.RegularToralSemisimpleProof

set_option backward.isDefEq.respectTransparency false

universe u

section Linear

/-- The kernel of `ad a` contains the kernel of `(ad a)²`. -/
def AdKernelStable {L : Type*} [LieRing L] (a : L) : Prop :=
  ∀ w : L, ⁅a, ⁅a, w⁆⁆ = 0 → ⁅a, w⁆ = 0

/-- The property pulls back along an injective map preserving zero and brackets. -/
theorem AdKernelStable.of_map {L L' : Type*} [LieRing L] [LieRing L'] (f : L → L')
    (hf : Function.Injective f) (h0 : f 0 = 0) (hl : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) {a : L}
    (h : AdKernelStable (f a)) : AdKernelStable a := by
  intro w hw
  apply hf
  rw [h0, hl]
  apply h
  rw [← hl, ← hl, hw, h0]

/-- If `ad a` is killed by `X * N(X)` with `N(0) ≠ 0`, then the kernels of `ad a` and
`(ad a)²` agree. -/
theorem adKernelStable_of_aeval {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (a : L)
    (N : K[X]) (h0 : N.eval 0 ≠ 0)
    (h : LieAlgebra.ad K L a * aeval (LieAlgebra.ad K L a) N = 0) : AdKernelStable a := by
  intro w hw
  obtain ⟨M, hM⟩ : X ∣ N - C (N.eval 0) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_self]
  have hN : N = C (N.eval 0) + M * X := by rw [mul_comm, ← hM]; ring
  have h' : aeval (LieAlgebra.ad K L a) N * LieAlgebra.ad K L a = 0 := by
    have hc : aeval (LieAlgebra.ad K L a) (N * X) = aeval (LieAlgebra.ad K L a) (X * N) := by
      rw [mul_comm]
    rw [map_mul, map_mul, aeval_X] at hc
    rw [hc, h]
  have hw' := LinearMap.congr_fun h' w
  rw [Module.End.mul_apply, LinearMap.zero_apply, hN, map_add, map_mul, aeval_C, aeval_X,
    LinearMap.add_apply, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, hw,
    map_zero, add_zero, Module.algebraMap_end_apply] at hw'
  exact (smul_eq_zero.mp hw').resolve_left h0

/-- Over a field, if the kernels of `ad a` and `(ad a)²` agree on a finite-dimensional Lie
algebra, then `ad a` is killed by `X * N(X)` for some `N` with `N(0) ≠ 0`. -/
theorem exists_aeval_of_adKernelStable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] {a : L} (h : AdKernelStable a) :
    ∃ N : F[X], N.eval 0 ≠ 0 ∧ LieAlgebra.ad F L a * aeval (LieAlgebra.ad F L a) N = 0 := by
  have hμ : aeval (LieAlgebra.ad F L a) (minpoly F (LieAlgebra.ad F L a)) = 0 := minpoly.aeval _ _
  have hμ0 : minpoly F (LieAlgebra.ad F L a) ≠ 0 :=
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  by_cases hc : (minpoly F (LieAlgebra.ad F L a)).eval 0 = 0
  · obtain ⟨N, hN⟩ : X ∣ minpoly F (LieAlgebra.ad F L a) := by
      rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
    refine ⟨N, fun hN0 => ?_, ?_⟩
    · obtain ⟨R, hR⟩ : X ∣ N := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
      have hR0 : X * R ≠ 0 := by
        intro h0
        apply hμ0
        rw [hN, hR, h0, mul_zero]
      have hk : aeval (LieAlgebra.ad F L a) (X * R) = 0 := by
        refine LinearMap.ext fun w => ?_
        rw [map_mul, aeval_X, Module.End.mul_apply, LinearMap.zero_apply, LieAlgebra.ad_apply]
        apply h
        have hw := LinearMap.congr_fun hμ w
        rw [hN, hR, map_mul, map_mul, aeval_X, Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.zero_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply] at hw
        exact hw
      have hd := natDegree_le_of_dvd (minpoly.dvd F _ hk) hR0
      rw [hN, hR, natDegree_X_mul hR0] at hd
      omega
    · rw [hN, map_mul, aeval_X] at hμ
      exact hμ
  · exact ⟨_, hc, by rw [hμ, mul_zero]⟩

end Linear

section Toral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A toral vector of a split pinning whose values on all roots are nonzero has
`ad`-kernel equal to the kernel of the square of `ad`: the endomorphism is diagonal on the
weight decomposition, with eigenvalue `0` on the zero weight space. -/
theorem adKernelStable_toralVector (p : SplitPinning G) (ξ : lieKernel p.torus.toGrp k)
    (hξ : ∀ i, (Lie.characterValue (p.rootDatum.root i) ξ.val : DualNumber k).snd ≠ 0) :
    AdKernelStable (toralVector p ξ) := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let c : characterLattice p.torus → k := fun χ =>
    (Lie.characterValue χ ξ.val : DualNumber k).snd
  let N : k[X] := ∏ i, (X - C (c (p.rootDatum.root i)))
  refine adKernelStable_of_aeval (K := k) (toralVector p ξ) N ?_ ?_
  · rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact hξ i
  · have hi := isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus p.inclusion
    refine LinearMap.ker_eq_top.mp (eq_top_iff.mpr ?_)
    rw [← hi.submodule_iSup_eq_top]
    refine iSup_le fun χ v hv => ?_
    have hA : LieAlgebra.ad k _ (toralVector p ξ) v = c χ • v :=
      GeometricLie.toral_bracket G p ξ χ v hv
    rw [LinearMap.mem_ker, Module.End.mul_apply,
      Module.End.aeval_apply_of_mem_apply_eq_smul hA, map_smul, hA, smul_smul]
    by_cases hbot : weightSpace p.inclusion χ = ⊥
    · rw [hbot] at hv
      rw [(Submodule.mem_bot k).mp hv, smul_zero]
    by_cases hz : c χ = 0
    · rw [hz, mul_zero, zero_smul]
    have hχ : χ ≠ 0 := by
      rintro rfl
      apply hz
      simp only [c, Lie.characterValue_zero, Units.val_one, TrivSqZeroExt.snd_one]
    obtain ⟨i, rfl⟩ := p.isRootDatum.2.1 ▸ (show χ ∈ roots p.inclusion from ⟨hχ, hbot⟩)
    have he : N.eval (c (p.rootDatum.root i)) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])
    rw [he, zero_mul, zero_smul]

end Toral

section BaseChange

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Conjugation by a point over a field is injective on the Lie algebra. -/
theorem adjoint_injective (g : Lie.AffinePoints G K) : Function.Injective (adjoint G K g) := by
  intro a b hab
  have h := congrArg (adjoint G K g⁻¹) hab
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h

end BaseChange

end Langlands.Endoscopy.Weighted.RegularToralSemisimpleProof

namespace Langlands.Endoscopy.Weighted.RationalLie

open RegularToralSemisimpleProof

set_option maxRecDepth 8192 in
/-- The adjoint endomorphism of a geometrically regular toral rational Lie vector is
annihilated by `X * N(X)` for a polynomial `N` with `N(0) ≠ 0`. -/
theorem regularToralSemisimple : RegularToralSemisimpleStatement.{u} := by
  intro F _ G _ _ x hx
  obtain ⟨K, _, _, p, ξ, hξ, g, hg⟩ := hx
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  refine exists_aeval_of_adKernelStable ?_
  have h1 : AdKernelStable (toralVector p ξ) := adKernelStable_toralVector p ξ hξ
  let E := Lie.kernelBaseChangeLieEquiv F K G
  have h2 : AdKernelStable (GroupScheme.adjoint G K g (GeometricLie.extend K G x).val) := by
    rw [hg]
    refine AdKernelStable.of_map E.symm E.symm.injective (map_zero _)
      (fun a b => LieEquiv.map_lie E.symm a b) ?_
    change AdKernelStable (E.symm (E (toralVector p ξ)))
    rw [LieEquiv.symm_apply_apply]
    exact h1
  have h3 : AdKernelStable (GeometricLie.extend K G x).val :=
    AdKernelStable.of_map (GroupScheme.adjoint G K g) (adjoint_injective g) (map_zero _)
      (Lie.adjoint_lie K g) h2
  exact AdKernelStable.of_map (lieKernelMapLinear G (Algebra.ofId F K))
    (Lie.lieKernelMapLinear_base_injective F K G) (map_zero _)
    (Lie.lieKernelMapLinear_lie _) h3

end Langlands.Endoscopy.Weighted.RationalLie
