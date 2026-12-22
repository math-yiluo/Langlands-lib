import Langlands.Algebra.JacobsonMorozov

/-! # A bounded nilpotence criterion for Jacobson–Morozov in positive characteristic -/

open Module LieAlgebra

set_option autoImplicit false

namespace Langlands.Algebra

private lemma nonzero_below_char (k : Type*) [Field k] {m : ℕ} (h : 0 < m)
    (hm : m < ringChar k) : (m : k) ≠ 0 :=
  fun e => Nat.not_dvd_of_pos_of_lt h hm ((ringChar.spec k m).mp e)

section Operators

private theorem pow_succ_mul_eq_of_commutator {R : Type*} [Ring R]
    {A B C : R} (hAB : A * B = B * A + C) (hAC : Commute A C) (n : ℕ) :
    A ^ (n + 1) * B = B * A ^ (n + 1) + (n + 1) • (C * A ^ n) := by
  induction n with
  | zero => simpa only [zero_add, pow_one, pow_zero, mul_one, one_nsmul] using hAB
  | succ n ih =>
    calc
      A ^ (n + 1 + 1) * B = A * (A ^ (n + 1) * B) := by rw [pow_succ', mul_assoc]
      _ = A * (B * A ^ (n + 1) + (n + 1) • (C * A ^ n)) := by rw [ih]
      _ = (B * A + C) * A ^ (n + 1) + (n + 1) • (C * A ^ (n + 1)) := by
        rw [mul_add, ← mul_assoc A B, hAB, mul_smul_comm, ← mul_assoc A C, hAC.eq, mul_assoc C A,
          ← pow_succ']
      _ = B * A ^ (n + 1 + 1) + (n + 1 + 1) • (C * A ^ (n + 1)) := by
        simp only [add_mul, mul_assoc B A, ← pow_succ', add_nsmul, one_nsmul]
        abel

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If the nilpotence exponent is less than the characteristic, a vanishing
second commutator forces the product to be nilpotent. -/
theorem nilpotentCommutatorProduct_of_pow_eq_zero (A B : End k V)
    {N : ℕ} (hN : A ^ N = 0) (hp : N < ringChar k)
    (hAC : Commute A (A * B - B * A)) : IsNilpotent (A * B) := by
  let C := A * B - B * A
  let T := A * B
  have hAB : A * B = B * A + C := by dsimp [C]; abel
  have hpow (m : ℕ) (u : V) :
      (A ^ (m + 1)) (B u) =
        B ((A ^ (m + 1)) u) + (m + 1) • C ((A ^ m) u) :=
    LinearMap.congr_fun (pow_succ_mul_eq_of_commutator hAB hAC m) u
  have hCshift (m : ℕ) (hml : m < N) {x : V} (hx : A x = 0) (hm : x ∈ (A ^ m).range) :
      C x ∈ (A ^ (m + 1)).range := by
    obtain ⟨u, hu⟩ := hm
    have hAu : (A ^ (m + 1)) u = 0 := by
      rw [pow_succ', Module.End.mul_apply, hu, hx]
    have h := hpow m u
    rw [hAu, map_zero, zero_add, hu] at h
    have hn : ((m + 1 : ℕ) : k) ≠ 0 :=
      nonzero_below_char k (by omega) (by omega)
    refine ⟨((m + 1 : ℕ) : k)⁻¹ • B u, ?_⟩
    rw [map_smul, h, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  have hCzero (x : V) (hx : A x = 0) : (C ^ N) x = 0 := by
    have hr (m : ℕ) (hm : m ≤ N) : (C ^ m) x ∈ (A ^ m).range := by
      induction m with
      | zero => rw [pow_zero, pow_zero]; exact ⟨x, rfl⟩
      | succ m ih =>
        rw [pow_succ' C, Module.End.mul_apply]
        apply hCshift m (by omega) ?_ (ih (by omega))
        have h := LinearMap.congr_fun (hAC.pow_right m).eq x
        change A ((C ^ m) x) = (C ^ m) (A x) at h
        rw [h, hx, map_zero]
    have h := hr N le_rfl
    rw [hN] at h
    obtain ⟨u, hu⟩ := h
    exact hu.symm
  have hT (m : ℕ) {x : V} (hx : (A ^ (m + 1)) x = 0) :
      (A ^ m) (T x) = (m + 1) • C ((A ^ m) x) := by
    have hh := hpow m x
    rw [hx, map_zero, zero_add] at hh
    change (A ^ m) (A (B x)) = _
    rwa [pow_succ, Module.End.mul_apply] at hh
  have hTstable (m : ℕ) {x : V} (hx : (A ^ (m + 1)) x = 0) :
      (A ^ (m + 1)) (T x) = 0 := by
    have h := LinearMap.congr_fun hAC.eq ((A ^ m) x)
    change A (C ((A ^ m) x)) = C (A ((A ^ m) x)) at h
    rw [pow_succ', Module.End.mul_apply] at hx ⊢
    rw [hT m (by rwa [pow_succ', Module.End.mul_apply]), map_nsmul, h, hx, map_zero, nsmul_zero]
  have hDrop (m : ℕ) {x : V} (hx : (A ^ (m + 1)) x = 0) :
      (A ^ m) ((T ^ N) x) = 0 := by
    have hh (i : ℕ) :
        (A ^ (m + 1)) ((T ^ i) x) = 0 ∧
          (A ^ m) ((T ^ i) x) = (((m + 1 : ℕ) : k) ^ i) • (C ^ i) ((A ^ m) x) := by
      induction i with
      | zero => simpa only [pow_zero, Module.End.one_apply, one_smul, and_true] using hx
      | succ i ih =>
        rw [pow_succ' T, Module.End.mul_apply]
        refine ⟨hTstable m ih.1, ?_⟩
        rw [hT m ih.1, ← Nat.cast_smul_eq_nsmul k, ih.2, map_smul, smul_smul,
          pow_succ' (C : End k V) i, Module.End.mul_apply, ← pow_succ']
    have hker : A ((A ^ m) x) = 0 := by simpa only [pow_succ', Module.End.mul_apply] using hx
    rw [(hh N).2, hCzero _ hker, smul_zero]
  have hTpow (m : ℕ) (x : V) (hx : (A ^ m) x = 0) : (T ^ (N * m)) x = 0 := by
    induction m generalizing x with
    | zero =>
      have h : x = 0 := by simpa using hx
      rw [h, map_zero]
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, Module.End.mul_apply]
      exact ih _ (hDrop m hx)
  exact ⟨N * N, LinearMap.ext fun x ↦ hTpow N x (by rw [hN]; rfl)⟩

end Operators

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- The square of the raising operator contains the nilpotent element in its range
when the Killing form is nondegenerate and the exponent is less than the characteristic. -/
theorem mem_range_ad_sq_of_pow_eq_zero [IsKilling k L] (e : L)
    {n : ℕ} (he : LieAlgebra.ad k L e ^ n = 0) (hp : n < ringChar k)
    : e ∈ (LieAlgebra.ad k L e ^ 2).range := by
  let A := LieAlgebra.ad k L e
  let B := killingForm k L
  have hB : B.Nondegenerate := IsKilling.killingForm_nondegenerate k L
  have hskew (x y : L) : B (A x) y = -B x (A y) := LieModule.traceForm_apply_lie_apply' k L L e x y
  have hsq (x y : L) : B ((A ^ 2) x) y = B x ((A ^ 2) y) := by
    rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hskew, hskew, neg_neg]
  have hle : (A ^ 2).range ≤ B.orthogonal (A ^ 2).ker := by
    rintro _ ⟨x, rfl⟩ y hy
    change B y ((A ^ 2) x) = 0
    rw [← hsq, LinearMap.mem_ker.mp hy, map_zero]
    rfl
  have heq : (A ^ 2).range = B.orthogonal (A ^ 2).ker := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearMap.BilinForm.finrank_orthogonal hB]
    exact Nat.sub_le_of_le_add (A ^ 2).finrank_range_add_finrank_ker.ge
  change e ∈ (A ^ 2).range
  rw [heq]
  intro y hy
  have hy' : ⁅e, ⁅e, y⁆⁆ = 0 := by
    have h := LinearMap.mem_ker.mp hy
    rw [pow_two, Module.End.mul_apply] at h
    exact h
  let D := LieAlgebra.ad k L y
  have hc : Commute A (A * D - D * A) := by
    apply sub_eq_zero.mp
    change ⁅LieAlgebra.ad k L e, ⁅LieAlgebra.ad k L e, LieAlgebra.ad k L y⁆⁆ = 0
    rw [← LieHom.map_lie, ← LieHom.map_lie, hy', map_zero]
  have hnil := nilpotentCommutatorProduct_of_pow_eq_zero A D he hp hc
  change killingForm k L y e = 0
  rw [LieModule.traceForm_comm, killingForm_apply_apply, ← Module.End.mul_eq_comp]
  exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hnil)

/-- An Euler element in the image of the nilpotent adjoint action can be
completed to an `sl₂` triple. -/
theorem exists_isSl2Triple_of_euler_mem_ad_range_bounded {e h : L} (he : e ≠ 0)
    {n : ℕ} (hA : LieAlgebra.ad k L e ^ n = 0) (hp : n + 1 < ringChar k)
    (hhe : ⁅h, e⁆ = (2 : k) • e)
    (hr : h ∈ (LieAlgebra.ad k L e).range) : ∃ f : L, IsSl2Triple h e f := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact he (by simpa using LinearMap.congr_fun hA e)
  have htwo : (2 : k) ≠ 0 := by
    simpa using nonzero_below_char k (m := 2) (by omega) (by omega)
  let A := LieAlgebra.ad k L e
  let H := LieAlgebra.ad k L h
  obtain ⟨f₀, hf₀⟩ := hr
  let B := LieAlgebra.ad k L f₀
  have hAB₀ : A * B - B * A = H := by
    change ⁅LieAlgebra.ad k L e, LieAlgebra.ad k L f₀⁆ = _
    rw [← LieHom.map_lie, show ⁅e, f₀⁆ = h from hf₀]
  have hHA₀ : H * A - A * H = (2 : k) • A := by
    change ⁅LieAlgebra.ad k L h, LieAlgebra.ad k L e⁆ = _
    rw [← LieHom.map_lie, hhe, map_smul]
  have hAB : A * B = B * A + H := (sub_eq_iff_eq_add.mp hAB₀).trans (add_comm _ _)
  have hHA : H * A = A * H + (2 : k) • A := (sub_eq_iff_eq_add.mp hHA₀).trans (add_comm _ _)
  let T := H + (2 : k) • (1 : End k L)
  let K := A.ker
  have hTA : A * T = H * A := by
    change A * (H + (2 : k) • 1) = H * A
    rw [mul_add, mul_smul_comm, mul_one, hHA]
  have hK (v : L) (hv : v ∈ K) : T v ∈ K := by
    change A (T v) = 0
    rw [← Module.End.mul_apply, hTA, Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
  let Q := T.restrict hK
  have hQ : Function.Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    have hTx : T (x : L) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hAx : A (x : L) = 0 := LinearMap.mem_ker.mp x.property
    have hHx : H (x : L) = -((2 : k) • (x : L)) := by
      calc
        H (x : L) = T (x : L) - (2 : k) • (x : L) := (add_sub_cancel_right _ _).symm
        _ = _ := by rw [hTx, zero_sub]
    have hdeep (m : ℕ) (hm : m ≤ n) : (x : L) ∈ (A ^ m).range := by
      induction m with
      | zero => exact ⟨x, by rw [pow_zero, Module.End.one_apply]⟩
      | succ m ih =>
        obtain ⟨y, hy⟩ := ih (by omega)
        have hAy : (A ^ (m + 1)) y = 0 := by rw [pow_succ', Module.End.mul_apply, hy, hAx]
        have hh := LinearMap.congr_fun (pow_succ_mul_eq_of_sl2_pair hAB hHA m) y
        change (A ^ (m + 1)) (B y) =
          B ((A ^ (m + 1)) y) + ((m : k) + 1) • (H ((A ^ m) y) - (m : k) • (A ^ m) y) at hh
        rw [hAy, map_zero, zero_add, hy, hHx, ← neg_smul, ← sub_smul, smul_smul] at hh
        let c : k := ((m : k) + 1) * (-2 - (m : k))
        have hcast : -2 - (m : k) = -((m + 2 : ℕ) : k) := by push_cast; ring
        have hc : c ≠ 0 := by
          apply mul_ne_zero
          · simpa using nonzero_below_char k (m := m+1) (by omega) (by omega)
          · rw [hcast]
            exact neg_ne_zero.mpr (nonzero_below_char k (by omega) (by omega))
        refine ⟨c⁻¹ • B y, ?_⟩
        rw [map_smul, hh, ← show c = ((m : k) + 1) * (-2 - (m : k)) from rfl,
          smul_smul, inv_mul_cancel₀ hc, one_smul]
    obtain ⟨y, hy⟩ := hdeep n le_rfl
    change A ^ n = 0 at hA
    rw [hA] at hy
    exact hy.symm
  have hfK : T f₀ ∈ K := by
    change A (T f₀) = 0
    rw [← Module.End.mul_apply, hTA, Module.End.mul_apply, show A f₀ = h from hf₀]
    exact lie_self h
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hQ ⟨T f₀, hfK⟩
  have hyT : T (y : L) = T f₀ := congrArg Subtype.val hy
  have hTf : T (f₀ - (y : L)) = 0 := by rw [map_sub, hyT, sub_self]
  have hAs : A (y : L) = 0 := LinearMap.mem_ker.mp y.property
  refine ⟨f₀ - (y : L), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h0
    exact (smul_ne_zero htwo he) (by simpa [h0] using hhe.symm)
  · change A (f₀ - (y : L)) = h
    rw [map_sub, hAs, sub_zero]
    exact hf₀
  · simpa only [← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat] using hhe
  · change H (f₀ - (y : L)) = -(2 • (f₀ - (y : L)))
    have hh : H (f₀ - (y : L)) = -((2 : k) • (f₀ - (y : L))) := by
      calc
        _ = T (f₀ - (y : L)) - (2 : k) • (f₀ - (y : L)) := (add_sub_cancel_right _ _).symm
        _ = _ := by rw [hTf, zero_sub]
    simpa only [← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat] using hh

end Langlands.Algebra
