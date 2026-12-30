import Langlands.GroupScheme.KottwitzRankSignHilbertStatement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Comparing Killing diagonals with the radical filled by unit lines -/

noncomputable section
open Module Finset
open scoped Classical

namespace Langlands.GroupScheme.KottwitzHilbert

section Bilinear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {n : ℕ} {B : LinearMap.BilinForm K V} (e : Basis (Fin n) K V)
  (ho : B.IsOrthoᵢ e) {a : Fin n → K} (ha : ∀ i, B (e i) (e i) = a i)

include ho ha

private lemma eval_basis (x : V) (i : Fin n) : B x (e i) = e.equivFun x i * a i := by
  conv_lhs => rw [← e.sum_repr x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_eq_single i]
  · rw [ha]; rfl
  · intro j _ hj
    simp [show B (e j) (e i) = 0 from ho hj]
  · simp

private lemma radical_iff (x : V) :
    x ∈ LinearMap.ker B ↔ ∀ i, a i ≠ 0 → e.equivFun x i = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx i hi
    have h := eval_basis e ho ha x i
    rw [hx, LinearMap.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hi
  · intro h
    apply e.ext
    intro i
    rw [eval_basis e ho ha, LinearMap.zero_apply]
    by_cases hi : a i = 0
    · rw [hi, mul_zero]
    · rw [h i hi, zero_mul]

private lemma radical_card :
    Fintype.card {i // a i = 0} = finrank K (LinearMap.ker B) := by
  let p : LinearMap.ker B →ₗ[K] ({i // a i = 0} → K) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp
      (e.equivFun.toLinearMap.comp (LinearMap.ker B).subtype)
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply e.equivFun.injective
      funext i
      by_cases hi : a i = 0
      · exact congrFun h ⟨i, hi⟩
      · rw [(radical_iff e ho ha _).mp x.property i hi,
          (radical_iff e ho ha _).mp y.property i hi]
    · intro y
      let f : Fin n → K := fun i => if h : a i = 0 then y ⟨i, h⟩ else 0
      have hf : e.equivFun.symm f ∈ LinearMap.ker B := by
        rw [radical_iff e ho ha, LinearEquiv.apply_symm_apply]
        intro i hi
        simp [f, hi]
      refine ⟨⟨_, hf⟩, ?_⟩
      funext i
      change e.equivFun (e.equivFun.symm f) i = y i
      rw [LinearEquiv.apply_symm_apply]
      exact dite_eq_left i.property
  rw [(LinearEquiv.ofBijective p hp).finrank_eq, Module.finrank_fintype_fun_eq_card]

private lemma filled_eval (x : V) (f : Fin n → K)
    (hf : ∀ i, a i ≠ 0 → f i = e.equivFun x i) :
    (∑ i, (coefficient (a i) : K) * f i ^ 2) =
      (∑ i : {i // a i = 0}, f i ^ 2) - B x x := by
  have he : B x x = ∑ i, a i * f i ^ 2 := by
    conv_lhs => arg 2; rw [← e.sum_repr x]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, eval_basis e ho ha]
    change e.equivFun x i * (e.equivFun x i * a i) = _
    by_cases hi : a i = 0
    · simp [hi]
    · rw [hf i hi]; ring
  rw [he]
  rw [eq_sub_iff_add_eq, ← sum_add_distrib,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => a i = 0)]
  have hz : (∑ i : {i // ¬a i = 0},
      ((coefficient (a i) : K) * f i ^ 2 + a i * f i ^ 2)) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [coefficient, i.property]
  rw [hz, add_zero]
  apply sum_congr rfl
  intro i _
  simp [coefficient, i.property]

/-- A change of orthogonal bases induces an isometry on replacing zero coefficients
by `1` and negating all other coefficients. -/
theorem filled_diagonal_isometry (d : Basis (Fin n) K V) (hd : B.IsOrthoᵢ d)
    {b : Fin n → K} (hb : ∀ i, B (d i) (d i) = b i) :
    ∃ T : (Fin n → K) ≃ₗ[K] (Fin n → K), ∀ x,
      (∑ i, (coefficient (b i) : K) * T x i ^ 2) =
      ∑ i, (coefficient (a i) : K) * x i ^ 2 := by
  let σ : {i // b i = 0} ≃ {i // a i = 0} := Fintype.equivOfCardEq
    ((radical_card d hd hb).trans (radical_card e ho ha).symm)
  let p : V →ₗ[K] (Fin n → K) := LinearMap.pi fun i =>
    if hi : b i = 0 then (LinearMap.proj (σ ⟨i, hi⟩).val).comp e.equivFun.toLinearMap
    else (LinearMap.proj i).comp d.equivFun.toLinearMap
  have pz (x : V) (i : {i // b i = 0}) : p x i = e.equivFun x (σ i) := by
    simp [p, i.property]
  have pn (x : V) (i : Fin n) (hi : b i ≠ 0) : p x i = d.equivFun x i := by
    simp [p, hi]
  have pinj : Function.Injective p := by
    refine (injective_iff_map_eq_zero p).mpr fun x hx => ?_
    have hrad : x ∈ LinearMap.ker B := by
      rw [radical_iff d hd hb]
      intro i hi
      rw [← pn x i hi, hx, Pi.zero_apply]
    apply e.equivFun.injective
    rw [map_zero]
    funext i
    by_cases hi : a i = 0
    · have h := pz x (σ.symm ⟨i, hi⟩)
      rw [hx, Pi.zero_apply, Equiv.apply_symm_apply] at h
      exact h.symm
    · exact (radical_iff e ho ha x).mp hrad i hi
  let P := LinearEquiv.ofInjectiveOfFinrankEq p pinj e.equivFun.finrank_eq
  refine ⟨e.equivFun.symm.trans P, fun x => ?_⟩
  let y := e.equivFun.symm x
  have hy : e.equivFun y = x := e.equivFun.apply_symm_apply _
  change (∑ i, (coefficient (b i) : K) * p y i ^ 2) = _
  rw [filled_eval d hd hb y _ (pn y), filled_eval e ho ha y x (fun i _ => congrFun hy.symm i)]
  congr 1
  exact Fintype.sum_equiv σ _ _ fun i => by rw [pz, hy]

end Bilinear

end Langlands.GroupScheme.KottwitzHilbert
