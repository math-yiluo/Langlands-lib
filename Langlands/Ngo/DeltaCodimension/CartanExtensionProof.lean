import Langlands.Ngo.DeltaCodimension.GeometricJets
import Mathlib.RingTheory.Flat.Equalizer

/-! # Extending the split Cartan and twisted coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet
open scoped TensorProduct

namespace CartanExtension

variable {k K ι X Y : Type*} [Field k] [Field K] [AddCommGroup X] [AddCommGroup Y]
  {n : ℕ} (B : Basis (Fin n) ℤ X)

section

variable (k K) [Algebra k K]

private def extend : K ⊗[k] Local.toralLie k X ≃ₗ[K] Local.toralLie K X :=
  ((cartanBasis k B).baseChange K).equiv (cartanBasis K B) (Equiv.refl _)

/-- The formula on characters is independent of the integral basis used in `extend`. -/
private lemma extend_eval (v : Local.toralLie k X) (x : X) :
    extend k K B (1 ⊗ₜ[k] v) (1 ⊗ₜ[ℤ] x) = algebraMap k K (v (1 ⊗ₜ[ℤ] x)) := by
  have h : (Dual.eval K (K ⊗[ℤ] X) (1 ⊗ₜ[ℤ] x)).comp (extend k K B).toLinearMap =
      ((Algebra.linearMap k K).comp (Dual.eval k (k ⊗[ℤ] X) (1 ⊗ₜ[ℤ] x))).liftBaseChange K := by
    apply ((cartanBasis k B).baseChange K).ext
    intro i
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, extend, Basis.equiv_apply,
      Equiv.refl_apply, Basis.baseChange_apply, LinearMap.liftBaseChange_one_tmul]
    simp [cartanBasis, Basis.baseChange_repr_tmul]
  simpa [LinearMap.liftBaseChange_one_tmul] using LinearMap.congr_fun h (1 ⊗ₜ[k] v)

private lemma extend_action (P : RootDatum ι X Y) (w : P.weylGroup) (v : Local.toralLie k X) :
    extend k K B (1 ⊗ₜ[k] Local.lieAction k P w v) =
      Local.lieAction K P w (extend k K B (1 ⊗ₜ[k] v)) := by
  apply (LinearMap.liftBaseChangeEquiv (R := ℤ) (M := X) (N := K) K).symm.injective
  apply LinearMap.ext
  intro x
  rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.liftBaseChangeEquiv_symm_apply,
    Local.lieAction_apply, extend_eval, extend_eval, Local.lieAction_apply]

private lemma conductor_formula {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (w : V ≃ₗ[F] V) : conductor w = finrank F V - finrank F (w.toLinearMap - LinearMap.id).ker := by
  have h : weightSpace w 1 0 = (w.toLinearMap - LinearMap.id).ker := by simp [weightSpace]
  rw [conductor, h]

private lemma dim_eq {V : Type*} [AddCommGroup V] [Module k V] :
    finrank k V = finrank K (K ⊗[k] V) := Module.finrank_baseChange.symm

include B in
private lemma conductor_eq (P : RootDatum ι X Y) (w : P.weylGroup) :
    conductor (Local.lieAction k P w) = conductor (Local.lieAction K P w) := by
  let e := extend k K B
  let d := (Local.lieAction k P w).toLinearMap - LinearMap.id
  let D := (Local.lieAction K P w).toLinearMap - LinearMap.id
  let t := TensorProduct.AlgebraTensorModule.lTensor K K d
  have h : e.toLinearMap.comp t = D.comp e.toLinearMap := by
    apply ((cartanBasis k B).baseChange K).ext
    intro i
    simp only [Basis.baseChange_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      t, TensorProduct.AlgebraTensorModule.lTensor_tmul, d, D, LinearMap.sub_apply,
      LinearMap.id_apply, TensorProduct.tmul_sub, map_sub, e, extend_action]
  have hker : t.ker.map e.toLinearMap = D.ker := by
    apply Submodule.ext
    intro y
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
      ← e.map_eq_zero_iff, ← LinearEquiv.coe_coe, ← LinearMap.comp_apply, h,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
  -- Flatness identifies the fixed space after extension with the tensor of the kernel.
  have hk : finrank k d.ker = finrank K D.ker := by
    refine Eq.trans ?_ ((d.tensorKerEquiv K K).trans (e.ofSubmodules _ _ hker)).finrank_eq
    exact dim_eq k K (V := ↥d.ker)
  rw [conductor_formula, conductor_formula]
  rw [dim_eq k K (V := Local.toralLie k X), e.finrank_eq, hk]

variable {k} {P : RootDatum ι X Y} {w : P.weylGroup} {ζ : k} {ℓ r : ℕ}
  (E : TwistedBasis (Local.lieAction k P w) ζ ℓ r)

private def extendBasis : TwistedBasis (Local.lieAction K P w) (algebraMap k K ζ) ℓ r where
  period_pos := E.period_pos
  primitive := E.primitive.map_of_injective (algebraMap k K).injective
  basis := (E.basis.baseChange K).map (extend k K B)
  shift := E.shift
  eigen i := by
    have he := E.eigen i
    simp only [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, LinearMap.id_apply, sub_eq_zero, Basis.map_apply,
      Basis.baseChange_apply] at he ⊢
    rw [← extend_action, ← map_pow, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, he]

private lemma jet_coeff (N : ℕ) [DecidableEq (Fin r × Fin N)]
    (i : ι) (j : ℕ) (l : Fin r × Fin N) :
    algebraMap k K (E.jetForm N (rootForm k P i) j (Pi.single l 1)) =
      (extendBasis K B E).jetForm N (rootForm K P i) j (Pi.single l 1) := by
  by_cases h : j / ℓ < N
  · simp only [TwistedBasis.jetForm, dite_eq_left h, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : (E.shift a).val = j % ℓ
    · by_cases hl : (a, (⟨j / ℓ, h⟩ : Fin N)) = l
      · simp [extendBasis, ha, rootForm, extend_eval, hl, Algebra.algebraMap_eq_smul_one]
      · simp [extendBasis, ha, hl]
    · simp [extendBasis, ha]
  · simp [TwistedBasis.jetForm, h]

private lemma sourceLocus_iff (N : ℕ) (m : ι → ℕ) (z : Fin r × Fin N → K) :
    point (algebraMap k K) z ∈ E.sourceLocus N (rootForm k P) m ↔
    point (RingHom.id K) z ∈ (extendBasis K B E).sourceLocus N (rootForm K P) m := by
  have mem (i : ι) (j : ℕ) :
      linearPolynomial (E.jetForm N (rootForm k P i) j) ∈
          RingHom.ker (MvPolynomial.eval₂Hom (algebraMap k K) z) ↔
      linearPolynomial ((extendBasis K B E).jetForm N (rootForm K P i) j) ∈
          RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id K) z) := by
    simp only [RingHom.mem_ker, linearPolynomial, map_sum, map_mul,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply, jet_coeff K B E]
  exact and_congr (forall_congr' fun ij => mem ij.1 ij.2.val)
    (forall_congr' fun i => not_congr (mem i (m i)))

/-- The coordinates of the extended basis work with any integral basis `C`. -/
private lemma map_matrix (C : Basis (Fin r) ℤ X) (j a : Fin r) :
    PowerSeries.map (algebraMap k K) (E.matrix (cartanBasis k C) j a) =
    (extendBasis K B E).matrix (cartanBasis K C) j a := by
  simp only [TwistedBasis.matrix, Matrix.of_apply, map_mul, map_pow, PowerSeries.map_C,
    PowerSeries.map_X, extendBasis, Basis.map_apply, Basis.baseChange_apply, cartanBasis,
    Basis.dualBasis_repr, extend_eval]

private lemma isTwist (C : Basis (Fin r) ℤ X) (f : Fin r → MvPolynomial (Fin r) k)
    (g : Fin r → MvPolynomial (Fin r) (PowerSeries k))
    (hg : E.IsTwist (cartanBasis k C) f g) :
    (extendBasis K B E).IsTwist (cartanBasis K C)
      (fun i => MvPolynomial.map (algebraMap k K) (f i))
      (fun i => MvPolynomial.map (PowerSeries.map (algebraMap k K)) (g i)) := by
  intro i
  let φ := algebraMap k K
  have h : (PowerSeries.expand ℓ E.period_pos.ne' (R := K)).toRingHom.comp (PowerSeries.map φ) =
      (PowerSeries.map φ).comp (PowerSeries.expand ℓ E.period_pos.ne').toRingHom := by
    exact RingHom.ext fun p => (PowerSeries.map_expand ℓ E.period_pos.ne' φ p).symm
  rw [MvPolynomial.map_map, h, ← MvPolynomial.map_map, hg, MvPolynomial.eval₂_comp_left,
    MvPolynomial.eval₂_map]
  congr 1
  · apply RingHom.ext
    intro c
    simp [φ]
  · funext j
    simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      φ, map_matrix K B E]

end
end CartanExtension

open CartanExtension in
/-- Scalar extension preserves the fixed-space defect, the twisted jet conditions
and the polynomial substitution for compatible generators. -/
theorem cartanExtension : CartanExtensionStatement := by
  intro k K _ _ φ ι X Y _ _ _ _ P _ w
  let _ := φ.toAlgebra
  let B := finBasis ℤ X
  refine ⟨conductor_eq k K B P w, ?_⟩
  intro ζ E
  refine ⟨extendBasis K B E, rfl, sourceLocus_iff K B E, ?_⟩
  intro C F G hFG g hg
  rw [show G.polynomial C = fun i => MvPolynomial.map φ (F.polynomial C i) from funext (hFG C)]
  exact isTwist K B E C _ g hg

end Langlands.Ngo.DeltaCodimension
