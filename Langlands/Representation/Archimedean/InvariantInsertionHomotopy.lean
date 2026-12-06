import Langlands.Algebra.EnvelopingInsertion
import Langlands.Representation.Archimedean.WignerLemma
import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Langlands.Representation.Archimedean.LinearActionAndDual

/-! # The relative cochain contraction from an invariant insertion tensor -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct BigOperators

namespace Langlands.Archimedean

open Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M]

local notation "E" => Module.End ℂ M

theorem conjAlgEquiv_apply_image (e : M ≃ₗ[ℂ] M) (b : E) (x : M) :
    e.conjAlgEquiv ℂ b (e x) = e (b x) := by
  change e (b (e.symm (e x))) = e (b x)
  rw [e.symm_apply_apply]

private def insertionPairing (f : L →ₗ[ℂ] M) : L ⊗[ℂ] E →ₗ[ℂ] M :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun x b => b (f x))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp))

@[simp] private theorem insertionPairing_tmul (f : L →ₗ[ℂ] M) (x : L) (b : E) :
    insertionPairing f (x ⊗ₜ[ℂ] b) = b (f x) := rfl

private def insertionHomotopy {n : ℕ} (a : Fin n → L) (b : Fin n → E)
    (q : ℕ) (f : L [⋀^Fin (q + 1)]→ₗ[ℂ] M) :
    L [⋀^Fin q]→ₗ[ℂ] M :=
  ∑ r, (b r).compAlternatingMap (f.curryLeft (a r))

private theorem insertionHomotopy_apply {n : ℕ} (a : Fin n → L) (b : Fin n → E)
    (q : ℕ) (f : L [⋀^Fin (q + 1)]→ₗ[ℂ] M) (x : Fin q → L) :
    insertionHomotopy a b q f x = ∑ r, b r (f (Fin.cons (a r) x)) := by
  simp only [insertionHomotopy, FunLike.coe_sum, Finset.sum_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.curryLeft_apply_apply]
  rfl

private theorem sum_lie_insertion {n : ℕ} {a : Fin n → L} {b : Fin n → E}
    {π : L →ₗ⁅ℂ⁆ E}
    (hinv : ∀ y : L, ∑ r, (⁅y, a r⁆ ⊗ₜ[ℂ] b r + a r ⊗ₜ[ℂ] ⁅π y, b r⁆) = 0)
    (y : L) (g : L →ₗ[ℂ] M) :
    (∑ r : Fin n, π y (b r (g (a r)))) =
      (∑ r : Fin n, b r (π y (g (a r)))) - (∑ r : Fin n, b r (g ⁅y, a r⁆)) := by
  have h := congrArg (insertionPairing g) (hinv y)
  simp only [map_sum, map_add, insertionPairing_tmul, Ring.lie_def,
    LinearMap.sub_apply, Module.End.mul_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, map_zero] at h
  calc
    _ = (∑ r, b r (π y (g (a r)))) - (∑ r, b r (g ⁅y, a r⁆)) +
          ((∑ r, b r (g ⁅y, a r⁆)) + ((∑ r, π y (b r (g (a r)))) -
            (∑ r, b r (π y (g (a r)))))) := by abel
    _ = _ := by rw [h, add_zero]

private theorem insertionHomotopy_identity {n : ℕ} {a : Fin n → L} {b : Fin n → E}
    {π : L →ₗ⁅ℂ⁆ E}
    (hinv : ∀ y : L, ∑ r, (⁅y, a r⁆ ⊗ₜ[ℂ] b r + a r ⊗ₜ[ℂ] ⁅π y, b r⁆) = 0)
    (c : ℂ) (hscalar : ∀ m : M, ∑ r, b r (π (a r) m) = c • m)
    (q : ℕ) (f : L [⋀^Fin (q + 1)]→ₗ[ℂ] M) (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q (insertionHomotopy a b q f) x +
      ∑ r, b r (chevalleyEilenbergDifferential π (q + 1) f (Fin.cons (a r) x)) = c • f x := by
  have key (j : Fin (q + 1)) :
      ∑ r, π (x j) (b r (f (Fin.cons (a r) (Fin.removeNth j x)))) =
        ∑ r, b r (π (x j) (f (Fin.cons (a r) (Fin.removeNth j x)))) +
          ∑ r, b r (f (Fin.cons ⁅a r, x j⁆ (Fin.removeNth j x))) := by
    have h := sum_lie_insertion hinv (x j) (consLinearMap f (Fin.removeNth j x))
    simp only [consLinearMap_apply] at h
    rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← lie_skew (a r) (x j),
      ← consLinearMap_apply f (Fin.removeNth j x) (-⁅x j, a r⁆),
      map_neg, map_neg, consLinearMap_apply]
  have hH : ∑ r, b r (chevalleyEilenbergDifferential π (q + 1) f (Fin.cons (a r) x)) =
      c • f x - ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        (∑ r, b r (π (x j) (f (Fin.cons (a r) (Fin.removeNth j x)))) +
          (∑ r, b r (f (Fin.cons ⁅a r, x j⁆ (Fin.removeNth j x))) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
              ∑ r, b r (f (Fin.cons (a r)
                (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆))))) := by
    simp only [chevalleyEilenbergDifferential_cons, map_sub, map_sum, map_zsmul, map_add,
      Finset.sum_sub_distrib, hscalar]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.univ)]
  have hd : chevalleyEilenbergDifferential π q (insertionHomotopy a b q f) x =
      ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ r, π (x j) (b r (f (Fin.cons (a r) (Fin.removeNth j x)))) +
      ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
          ∑ r, b r (f (Fin.cons (a r)
            (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆))) := by
    rw [chevalleyEilenbergDifferential_apply]
    simp only [insertionHomotopy_apply, map_sum, Finset.smul_sum]
  rw [hd, hH]
  simp only [key, smul_add, Finset.sum_add_distrib]
  abel

private theorem insertionHomotopy_mem_relativeCochains
    {n : ℕ} {a : Fin n → L} {b : Fin n → E} {π : L →ₗ⁅ℂ⁆ E}
    (hinv : ∀ y : L, ∑ r, (⁅y, a r⁆ ⊗ₜ[ℂ] b r + a r ⊗ₜ[ℂ] ⁅π y, b r⁆) = 0)
    (k : LieSubalgebra ℂ L) {q : ℕ} {f : L [⋀^Fin (q + 1)]→ₗ[ℂ] M}
    (hf : f ∈ relativeCochains π k (q + 1)) :
    insertionHomotopy a b q f ∈ relativeCochains π k q := by
  rw [mem_relativeCochains_iff] at hf ⊢
  refine ⟨fun x i hx => ?_, fun y hy x => ?_⟩
  · rw [insertionHomotopy_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hf.1 (Fin.cons (a r) x) i.succ (by rwa [Fin.cons_succ]), map_zero]
  · have h := sum_lie_insertion hinv y (consLinearMap f x)
    simp only [consLinearMap_apply] at h
    rw [insertionHomotopy_apply, map_sum, h]
    simp only [hf.2 y hy, Fin.sum_univ_succ (n := q), Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ← Fin.cons_update, map_add, map_sum, Finset.sum_add_distrib,
      insertionHomotopy_apply, add_sub_cancel_left]
    exact Finset.sum_comm

private theorem insertionHomotopy_mem_equivariantCochains
    {n : ℕ} {a : Fin n → L} {b : Fin n → E} (P : HarishChandraPair K L)
    (ρ : Representation ℂ K M)
    (hinv : ∀ k, ∑ r, P.ad k (a r) ⊗ₜ[ℂ] (representationLinearEquiv ρ k).conjAlgEquiv ℂ (b r) =
      ∑ r, a r ⊗ₜ[ℂ] b r)
    {q : ℕ} {f : L [⋀^Fin (q + 1)]→ₗ[ℂ] M} (hf : f ∈ P.equivariantCochains ρ (q + 1)) :
    insertionHomotopy a b q f ∈ P.equivariantCochains ρ q := by
  intro k x
  let y : Fin q → L := fun i => P.ad k (x i)
  let e := representationLinearEquiv ρ k
  rw [insertionHomotopy_apply, insertionHomotopy_apply, map_sum]
  have h := congrArg (insertionPairing (consLinearMap f y)) (hinv k)
  simp only [map_sum, insertionPairing_tmul, consLinearMap_apply] at h
  refine h.symm.trans (Finset.sum_congr rfl fun r _ => ?_)
  have hy : Fin.cons (P.ad k (a r)) y =
      fun i => P.ad k ((Fin.cons (a r) x : Fin (q + 1) → L) i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [y]
  rw [hy, hf k]
  exact conjAlgEquiv_apply_image e (b r) (f (Fin.cons (a r) x))

/-- An invariant Lie algebra insertion tensor with nonzero scalar evaluation contracts the
relative cochain complex, so its cohomology is zero. -/
theorem subsingleton_cohomology_of_insertionEvaluation (P : HarishChandraPair K L)
    (ρ : Representation ℂ K M) (π : L →ₗ⁅ℂ⁆ E) (s : L ⊗[ℂ] E)
    (hLie : ∀ y, insertionAdjoint (LieAlgebra.ad ℂ L y) (π y) s = 0)
    (hGroup : ∀ k, TensorProduct.map (P.ad k)
      ((representationLinearEquiv ρ k).conjAlgEquiv ℂ).toLinearMap s = s)
    {c : ℂ} (hc : c ≠ 0) (hEval : insertionEvaluation π.toLinearMap s = c • 1)
    (q : ℕ) : Subsingleton (P.cohomology ρ π q) := by
  obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq s
  have hLie' (y : L) : ∑ r, (⁅y, a r⁆ ⊗ₜ[ℂ] b r + a r ⊗ₜ[ℂ] ⁅π y, b r⁆) = 0 := by
    simpa only [map_sum, insertionAdjoint_tmul, LieAlgebra.ad_apply] using hLie y
  have hGroup' (k : K) :
      ∑ r, P.ad k (a r) ⊗ₜ[ℂ] (representationLinearEquiv ρ k).conjAlgEquiv ℂ (b r) =
        ∑ r, a r ⊗ₜ[ℂ] b r := by
    simpa only [map_sum, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply] using hGroup k
  have hscalar (m : M) : ∑ r, b r (π (a r) m) = c • m := by
    have h := LinearMap.congr_fun hEval m
    simpa only [map_sum, insertionEvaluation_tmul, LinearMap.sum_apply, Module.End.mul_apply,
      LieHom.coe_toLinearMap, LinearMap.smul_apply, Module.End.one_apply] using h
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr ?_)
  rintro ⟨z, hz⟩ -
  have hzC := Submodule.mem_inf.mp (Submodule.mem_inf.mp hz).1
  have hzD : chevalleyEilenbergDifferential π q z = 0 :=
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2
  cases q with
  | zero =>
    have hz0 : z = 0 := by
      ext x
      have h (r : Fin n) : chevalleyEilenbergDifferential π 0 z (Fin.cons (a r) x) = π (a r) (z x) := by
        simp only [chevalleyEilenbergDifferential_apply, Fin.sum_univ_succ,
          Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, Fin.val_zero, pow_zero,
          one_smul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, add_zero]
      have h0 := hscalar (z x)
      simp only [← h, hzD, Pi.zero_apply, map_zero, Finset.sum_const_zero] at h0
      rw [zero_apply]
      exact (smul_eq_zero.mp h0.symm).resolve_left hc
    subst hz0
    exact Submodule.zero_mem _
  | succ q =>
    have hf : insertionHomotopy a b q z ∈ P.cochains ρ π q :=
      ⟨insertionHomotopy_mem_relativeCochains hLie' P.kAlgebra hzC.1,
        insertionHomotopy_mem_equivariantCochains P ρ hGroup' hzC.2⟩
    refine ⟨c⁻¹ • insertionHomotopy a b q z, Submodule.smul_mem _ _ hf, ?_⟩
    funext x
    have h := insertionHomotopy_identity hLie' c hscalar q z x
    simp only [hzD, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at h
    rw [map_smul, Pi.smul_apply, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Langlands.Archimedean
