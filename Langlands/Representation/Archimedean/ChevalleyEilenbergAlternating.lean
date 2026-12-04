import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Langlands.Representation.Archimedean.WignerLemma
import Langlands.LinearAlgebra.AlternatingBracketSum

/-!
# The Chevalley–Eilenberg differential is alternating

The Library defines the Chevalley–Eilenberg differential `chevalleyEilenbergDifferential π q f`
of an alternating `q`-linear map `f` as a function of `q + 1` arguments. When `2` is invertible
in the base ring, this file writes that function as an alternating map,
built from Mathlib's alternatization `AlternatingMap.alternatizeUncurryFin`. The terms
`(-1)^j π(x_j) f(…, x̂_j, …)` alternatize `y ↦ π(y) ∘ f`; in degree zero they are the whole
differential. In positive degrees the differential is this alternatized action term minus one
half of the twice-alternatized map `(a, b) ↦ f(⁅a, b⁆, …)`, whose value at `x` is
`∑_{i<j} 2 (-1)^(i+j-1) f(⁅x_i, x_j⁆, …, x̂_i, …, x̂_j, …)`.

It also proves Cartan's criterion `mem_relativeCochains_of_differential`: an alternating map
that vanishes when one argument lies in a subalgebra `𝔨`, and whose differential vanishes when
the first argument lies in `𝔨`, is `𝔨`-equivariant, hence a relative cochain. This is the
identity `π(y) f(x) - ∑_i f(…, ⁅y, x_i⁆, …) = (d f)(y, x)` for such `f` and `y ∈ 𝔨`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Finset

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- The linear map `y ↦ π(y) ∘ f` from `L` to alternating `q`-linear maps. -/
def ceActionTerm (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ) (f : L [⋀^Fin q]→ₗ[R] V) :
    L →ₗ[R] L [⋀^Fin q]→ₗ[R] V where
  toFun y := (π y).compAlternatingMap f
  map_add' y z := by
    ext x
    simp
  map_smul' c y := by
    ext x
    simp

/-- The bilinear map `(a, b) ↦ f(⁅a, b⁆, ·)` from `L × L` to alternating `q`-linear maps. -/
def ceBracketTerm (q : ℕ) (f : L [⋀^Fin (q + 1)]→ₗ[R] V) :
    L →ₗ[R] L →ₗ[R] L [⋀^Fin q]→ₗ[R] V :=
  LinearMap.mk₂ R (fun a b => f.curryLeft ⁅a, b⁆)
    (fun a a' b => by rw [add_lie, map_add])
    (fun c a b => by rw [smul_lie, map_smul])
    (fun a b b' => by rw [lie_add, map_add])
    (fun c a b => by rw [lie_smul, map_smul])

/-- The Chevalley–Eilenberg differential of `f` as an alternating `(q + 1)`-linear map. -/
def chevalleyEilenbergAlternating [Invertible (2 : R)] (π : L →ₗ⁅R⁆ Module.End R V) :
    (q : ℕ) → L [⋀^Fin q]→ₗ[R] V → L [⋀^Fin (q + 1)]→ₗ[R] V
  | 0, f => AlternatingMap.alternatizeUncurryFin (ceActionTerm π 0 f)
  | q + 1, f => AlternatingMap.alternatizeUncurryFin (ceActionTerm π (q + 1) f) -
      (⅟2 : R) • AlternatingMap.alternatizeUncurryFin
        (AlternatingMap.alternatizeUncurryFinLM ∘ₗ ceBracketTerm q f)

private theorem invOf_two_smul_add_self [Invertible (2 : R)] (v : V) : (⅟2 : R) • (v + v) = v := by
  rw [← two_smul R v, smul_smul, invOf_mul_self, one_smul]

/-- The alternating map `chevalleyEilenbergAlternating π q f` is the Chevalley–Eilenberg
differential of `f`. -/
theorem chevalleyEilenbergAlternating_apply [Invertible (2 : R)]
    (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ) (f : L [⋀^Fin q]→ₗ[R] V) (x : Fin (q + 1) → L) :
    chevalleyEilenbergAlternating π q f x = chevalleyEilenbergDifferential π q f x := by
  cases q with
  | zero =>
    rw [chevalleyEilenbergDifferential_apply]
    simp [chevalleyEilenbergAlternating, AlternatingMap.alternatizeUncurryFin_apply,
      ceActionTerm]
  | succ q =>
    have hB := sum_update_removeNth_eq_neg_sum_vecCons f (fun a b => ⁅x a, x b⁆) x
    rw [chevalleyEilenbergDifferential_apply, hB, ← sub_eq_add_neg]
    simp only [chevalleyEilenbergAlternating, sub_apply, smul_apply,
      AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply]
    rw [AlternatingMap.alternatizeUncurryFin_apply]
    refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => rfl) ?_
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [ceBracketTerm, LinearMap.mk₂_apply]
    rw [← lie_skew (x j.succ), map_neg, neg_apply, sub_neg_eq_add,
      smul_comm (⅟2 : R), invOf_two_smul_add_self, AlternatingMap.curryLeft_apply_apply]

/-- `chevalleyEilenbergAlternating π q f` and the Chevalley–Eilenberg differential of `f`
are the same function. -/
theorem coe_chevalleyEilenbergAlternating [Invertible (2 : R)]
    (π : L →ₗ⁅R⁆ Module.End R V) (q : ℕ) (f : L [⋀^Fin q]→ₗ[R] V) :
    ⇑(chevalleyEilenbergAlternating π q f) = chevalleyEilenbergDifferential π q f :=
  funext (chevalleyEilenbergAlternating_apply π q f)

/-- Cartan's criterion: an alternating map vanishing when one argument lies in `k`, whose
Chevalley–Eilenberg differential vanishes when the first argument lies in `k`, is a relative
cochain. -/
theorem mem_relativeCochains_of_differential (π : L →ₗ⁅R⁆ Module.End R V)
    (k : LieSubalgebra R L) {q : ℕ} {f : L [⋀^Fin q]→ₗ[R] V}
    (h0 : ∀ (x : Fin q → L) (i : Fin q), x i ∈ k → f x = 0)
    (h1 : ∀ x : Fin (q + 1) → L, x 0 ∈ k → chevalleyEilenbergDifferential π q f x = 0) :
    f ∈ relativeCochains π k q := by
  refine ⟨h0, fun y hy x => ?_⟩
  have h := h1 (Fin.cons y x) (by simpa using hy)
  cases q with
  | zero =>
    have hx : Fin.removeNth 0 (Fin.cons y x : Fin 1 → L) = x := Subsingleton.elim _ _
    simpa [chevalleyEilenbergDifferential_apply, hx] using h
  | succ q =>
    rw [chevalleyEilenbergDifferential_cons] at h
    have hz : ∀ z : Fin q → L, f (Fin.cons y z) = 0 := fun z => h0 _ 0 (by simpa using hy)
    simp only [hz, map_zero, zero_add, add_zero, sum_const_zero] at h
    rw [sub_eq_zero] at h
    rw [h]
    refine sum_congr rfl fun j _ => ?_
    rw [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth]
    rfl

end Langlands.Archimedean
