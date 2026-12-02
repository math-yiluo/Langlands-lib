import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Complex.Basic

/-! # Spectral separation from a finite parabolic centre projection -/

noncomputable section

open Set Filter Polynomial
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global

/-- A Levi central element has a monic relation with coefficients in the ambient centre
whenever the parabolic centre projection is finite. -/
theorem exists_monicRelation_of_finiteCenterMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (p : R →ₐ[ℂ] S) (hp : p.Finite) (z : S) :
    ∃ (n : ℕ) (a : Fin n → R), z ^ n + (∑ i : Fin n, p (a i) * z ^ i.val) = 0 := by
  let : Algebra R S := p.toRingHom.toAlgebra
  have : Module.Finite R S := hp
  obtain ⟨q, hqM, hq⟩ := IsIntegral.of_finite R z
  have hq' : q.eval₂ p.toRingHom z = 0 := hq
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hqM.coeff_natDegree, map_one, one_mul] at hq'
  refine ⟨q.natDegree, fun i => q.coeff i.val, ?_⟩
  rw [add_comm]
  exact (congrArg (fun x => x + z ^ q.natDegree)
    (Fin.sum_univ_eq_sum_range (fun i => p (q.coeff i) * z ^ i) q.natDegree)).trans hq'

section Companion

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- With a monic relation on a finite test space, complex parameters for a nonzero
pairing lie in the finite spectrum of a fixed companion operator. Along an injective
parameter line, continuity gives vanishing at its centre. -/
def MonicCenterPairingSeparationStatement
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Prop :=
  ∀ (n : ℕ) (A : Fin n → Module.End ℂ V) (κ : ℝ → ℂ) (L : ℝ → Module.Dual ℂ V),
    Function.Injective κ →
    (∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ w : V,
      κ t ^ n * L t w + (∑ i : Fin n, κ t ^ i.val * L t (A i w)) = 0) →
    ∀ w : V, ContinuousAt (fun t => L t w) 0 → L 0 w = 0

set_option maxHeartbeats 750000 in
theorem monicCenterPairingSeparation : MonicCenterPairingSeparationStatement (V := V) := by
  intro n A κ L hκ hEq w hw
  apply tendsto_nhds_unique (l := 𝓝[≠] (0 : ℝ)) (hw.mono_left nhdsWithin_le_nhds)
  apply tendsto_const_nhds.congr'
  symm
  cases n with
  | zero =>
    filter_upwards [hEq] with t ht
    simpa using ht w
  | succ n =>
    classical
    let W := Fin (n + 1) → V
    let coords : Fin (n + 1) → W →ₗ[ℂ] V := Fin.cons 0
      (fun i : Fin n => (LinearMap.proj i.castSucc : W →ₗ[ℂ] V))
    let forward : W →ₗ[ℂ] W := LinearMap.pi coords
    let column : V →ₗ[ℂ] W := LinearMap.pi A
    let last : W →ₗ[ℂ] V := LinearMap.proj (Fin.last n)
    let D : Module.End ℂ W := forward - column.comp last
    let J (t : ℝ) : Module.Dual ℂ W := ∑ i : Fin (n + 1), κ t ^ i.val • (L t).comp (LinearMap.proj i)
    have hJ (t : ℝ) (x : W) : J t x = ∑ i : Fin (n + 1), κ t ^ i.val * L t (x i) := by
      simp only [J, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      rfl
    have hJAt (t : ℝ) (v : V) : J t (Pi.single (0 : Fin (n + 1)) v) = L t v := by
      rw [hJ, Fin.sum_univ_succ]
      simp
    let p := D.dualMap.charpoly
    have hp : p ≠ 0 := D.dualMap.charpoly_monic.ne_zero
    have hFin : {t : ℝ | p.IsRoot (κ t)}.Finite :=
      (Polynomial.finite_setOfPred_isRoot hp).preimage hκ.injOn
    have hAvoid : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ¬p.IsRoot (κ t) :=
      nhdsNE_le_cofinite 0 hFin.compl_mem_cofinite
    filter_upwards [hAvoid, hEq] with t ht hRel
    have hEigen (x : W) : J t (D x) = κ t * J t x := by
      have hForward : J t (forward x) = κ t * (∑ i : Fin n, κ t ^ i.val * L t (x i.castSucc)) := by
        have h0 : forward x 0 = 0 := by
          change coords 0 x = 0
          simp [coords]
        have hs (i : Fin n) : forward x i.succ = x i.castSucc := by
          change coords i.succ x = _
          simp only [coords, Fin.cons_succ]
          rfl
        rw [hJ, Fin.sum_univ_succ, Finset.mul_sum]
        simp only [h0, hs, map_zero, mul_zero, zero_add, Fin.val_succ, pow_succ', mul_assoc]
      have hCol : J t (column (last x)) = ∑ i : Fin (n + 1), κ t ^ i.val * L t (A i (last x)) := by
        rw [hJ]
        rfl
      have H := eq_neg_of_add_eq_zero_left (hRel (last x))
      rw [show D x = forward x - column (last x) from rfl, map_sub, hForward, hCol,
        hJ, Fin.sum_univ_castSucc (fun i => κ t ^ i.val * L t (x i)), mul_add,
        Fin.val_last]
      simp only [Fin.val_castSucc]
      rw [sub_eq_add_neg, ← H, pow_succ', mul_assoc]
      rfl
    have hZero : J t = 0 := by
      by_contra hJne
      have hVec : Module.End.HasEigenvector D.dualMap (κ t) (J t) :=
        ⟨Module.End.mem_eigenspace_iff.mpr (LinearMap.ext hEigen), hJne⟩
      exact ht ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
        (Module.End.hasEigenvalue_of_hasEigenvector hVec))
    rw [← hJAt, hZero]
    rfl

end Companion

end Langlands.Global
