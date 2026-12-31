import Langlands.GroupScheme.KottwitzTraceFilling
import Langlands.GroupScheme.KillingDiagonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Passing from the original Killing forms to filled diagonals -/

noncomputable section
open AlgebraicGeometry Module Finset
open scoped Classical
universe u
namespace Langlands.GroupScheme
namespace KottwitzHilbert

variable {K V ι : Type u} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {p : V →ₗ[K] (ι → K)}

private theorem periods_eq_ker [CharZero K] (hs : B.IsSymm) :
    periods (fun x => B x x) = LinearMap.ker B := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hx : B x x = 0 := by simpa using h 0 1
    ext y
    have hy := h y 1
    simp only [one_smul, map_add, LinearMap.add_apply, hs.eq y x, hx, add_zero] at hy
    rw [LinearMap.zero_apply]
    apply (mul_eq_zero.mp (show 2 * B x y = 0 by linear_combination hy)).resolve_left
    norm_num
  · intro h y c
    simp only [map_add, map_smul, hs.eq y x,
      h, LinearMap.zero_apply, smul_zero, add_zero]

private theorem period_card [CharZero K] [Fintype ι] (hs : B.IsSymm)
    (hp : PeriodCoordinates (fun x => B x x) p) :
    Fintype.card ι = finrank K (LinearMap.ker B) := by
  unfold PeriodCoordinates at hp
  rw [periods_eq_ker hs] at hp
  have hb : Function.Bijective (p.comp (LinearMap.ker B).subtype) := by
    constructor
    · intro x y h
      exact Subtype.ext ((hp (p y)).unique ⟨x.property, h⟩ ⟨y.property, rfl⟩)
    · intro a
      obtain ⟨x, ⟨hx, ha⟩, _⟩ := hp a
      exact ⟨⟨x, hx⟩, ha⟩
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq, finrank_fintype_fun_eq_card]

variable {n : ℕ} (e : Basis (Fin n) K V) (ho : B.IsOrthoᵢ e)
  {a : Fin n → K} (ha : ∀ i, B (e i) (e i) = a i)

-- The coordinate computations follow the proof of `filled_diagonal_isometry`
-- in `KillingDiagonalIsometry`, here with a prescribed map on the radical.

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

/-- Use the given period coordinates on zero lines and the original basis
coordinates on the other lines. -/
theorem fillPeriods_equiv [CharZero K] [Fintype ι] (hs : B.IsSymm)
    (hp : PeriodCoordinates (fun x => B x x) p) :
    ∃ T : (Fin n → K) ≃ₗ[K] V, fillPeriods (fun x => B x x) p ∘ T = filled a := by
  let σ : {i // a i = 0} ≃ ι := Fintype.equivOfCardEq
    ((radical_card e ho ha).trans (period_card hs hp).symm)
  let t : V →ₗ[K] (Fin n → K) := LinearMap.pi fun i =>
    if hi : a i = 0 then (LinearMap.proj (σ ⟨i, hi⟩)).comp p
    else (LinearMap.proj i).comp e.equivFun.toLinearMap
  have tz (x : V) (i : {i // a i = 0}) : t x i = p x (σ i) := by
    simp [t, i.property]
  have tn (x : V) (i : Fin n) (hi : a i ≠ 0) : t x i = e.equivFun x i := by
    simp [t, hi]
  have ht : Function.Injective t := by
    refine (injective_iff_map_eq_zero t).mpr fun x hx => ?_
    have hrad : x ∈ periods (fun y => B y y) := by
      rw [periods_eq_ker hs, radical_iff e ho ha]
      intro i hi
      rw [← tn x i hi, hx, Pi.zero_apply]
    have hz : p x = 0 := by
      funext j
      have h := tz x (σ.symm j)
      rw [hx, Pi.zero_apply, Equiv.apply_symm_apply] at h
      exact h.symm
    exact (hp 0).unique ⟨hrad, hz⟩ ⟨(periods _).zero_mem, map_zero p⟩
  let T := LinearEquiv.ofInjectiveOfFinrankEq t ht e.equivFun.finrank_eq
  have h (x : V) : filled a (T x) = fillPeriods (fun y => B y y) p x := by
    unfold fillPeriods
    change (∑ i, (coefficient (a i) : K) * t x i ^ 2) = _
    rw [filled_eval e ho ha x _ (tn x)]
    congr 1
    exact Fintype.sum_equiv σ _ _ fun i => by rw [tz]
  refine ⟨T.symm, funext fun v => ?_⟩
  rw [Function.comp_apply, ← h, T.apply_symm_apply]

end KottwitzHilbert

open KottwitzHilbert
open scoped Lie.FieldLie

set_option maxHeartbeats 1200000 in
/-- A decomposition of the original Killing forms gives one of the filled
negative Killing diagonals with the same rank parity. -/
theorem kottwitzKillingDecompositionReduction :
    KottwitzKillingDecompositionReductionStatement.{u} := by
  intro h K _ _ _ _ _ G _ hG hn q _
  have := hG.smooth
  have := q.isQuasiSplit.isConnectedReductive.smooth
  obtain ⟨r, z, hz, hD⟩ := h G hG hn q
  obtain ⟨dim, ι, hi, p, t, hp, ht, hfill⟩ := hD.fill (F := K) LinearMap.id
    (fun x => ⟨x, rfl⟩) (fun x => by simp) (fun x => by simp)
  obtain ⟨n, a, e, ho, ha⟩ := exists_killingDiagonal q.model
  obtain ⟨m, b, d, hd, hb⟩ := exists_killingDiagonal G
  have eq : n = m := by simpa [finrank_eq_card_basis e, finrank_eq_card_basis d] using dim
  subst m
  refine ⟨n, r, a, b, ⟨e, ho, ha⟩, ⟨d, hd, hb⟩, ⟨z, hz⟩, ?_⟩
  obtain ⟨T, hT⟩ := fillPeriods_equiv e ho ha ⟨LieModule.traceForm_comm K _ _⟩ hp
  obtain ⟨S, hS⟩ := fillPeriods_equiv d hd hb ⟨LieModule.traceForm_comm K _ _⟩ ht
  rw [← hT, ← hS]
  exact hfill.change T S

end Langlands.GroupScheme
