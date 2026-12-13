import Langlands.Geometry.FormalGroup.DieudonneReconstruct
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Extension of perfect fields on Dieudonné towers -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.FiniteDieudonneRealization

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p

variable {K : Type u} [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
local notation "W'" => WittVector p K
local instance wittAlgebra : Algebra W W' := (WittVector.map (algebraMap k K)).toAlgebra

open scoped TensorProduct

variable (A : DieudonneSystem p k) (B : DieudonneSystem p K)

omit [CharP K p] [PerfectRing K p] in
/-- Right exactness identifies the kernel after scalar extension. -/
theorem tensor_kernel (x : W' ⊗[W] A.sections) (h : (A.ev 1).baseChange W' x = 0) :
    ∃ z, (p : W') • z = x := by
  let f : A.sections →ₗ[W] A.sections := (p : W) • LinearMap.id
  have hf : Function.Exact f (A.ev 1) := by
    intro y
    rw [A.ev_eq_zero_iff, pow_one]
    rfl
  obtain ⟨z, hz⟩ := (lTensor_exact W' hf (A.ev_surjective 1) x).mp h
  refine ⟨z, ?_⟩
  change f.baseChange W' z = x at hz
  unfold f at hz
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
    LinearMap.id_apply, Nat.cast_smul_eq_nsmul] at hz
  rw [Nat.cast_smul_eq_nsmul]
  exact hz

variable (e : ∀ n : ℕ, (WittVector p K ⊗[WittVector p k] (A.M n).X) ≃ₗ[WittVector p K] (B.M n).X)

/-- The extension of the nth projection followed by the finite comparison. -/
def tensorEv (n : ℕ) : W' ⊗[W] A.sections →ₗ[W'] (B.M n).X :=
  (e n).toLinearMap.comp ((A.ev n).baseChange W')

theorem tensorEv_one (n : ℕ) (x : A.sections) : tensorEv A B e n (1 ⊗ₜ[W] x) =
    e n (1 ⊗ₜ[W] A.ev n x) := rfl

variable (he : ∀ {m n : ℕ} (h : m ≤ n) (x : (A.M n).X),
  e m (1 ⊗ₜ[WittVector p k] A.res h x) = B.res h (e n (1 ⊗ₜ[WittVector p k] x)))

include he in
theorem tensorEv_compat (z : W' ⊗[W] A.sections) {m n : ℕ} (h : m ≤ n) :
    B.res h (tensorEv A B e n z) = tensorEv A B e m z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, map_smul, tensorEv_one,
      tensorEv_one, ← he, A.res_ev]

include he in
/-- Assemble the comparison using its compatible projections. -/
def tensorLimit : W' ⊗[W] A.sections →ₗ[W'] B.sections where
  toFun z := ⟨fun n => tensorEv A B e n z, fun h => tensorEv_compat A B e he z h⟩
  map_add' x y := B.ext fun n => (tensorEv A B e n).map_add x y
  map_smul' a x := B.ext fun n => (tensorEv A B e n).map_smul a x

include he in
theorem tensorLimit_bijective : Function.Bijective (tensorLimit A B e he) := by
  apply DieudonneSystem.bijective_of_mod
  · intro x hx
    apply tensor_kernel A x
    apply (e 1).injective
    rw [map_zero]
    exact congrArg (B.ev 1) hx
  · intro y
    obtain ⟨x, hx⟩ := ((e 1).surjective.comp
      (LinearMap.baseChange_surjective W' (A.ev_surjective 1))) (B.ev 1 y)
    refine ⟨x, ?_⟩
    have heq := B.ev_eq_zero_iff 1 (tensorLimit A B e he x - y)
    rw [pow_one] at heq
    exact heq.mp (by rw [map_sub, sub_eq_zero]; exact hx)

/-- The comparison after extension of perfect fields is natural on towers. -/
theorem integral_baseChange (D : FiniteDieudonneRealization p k)
    (D' : FiniteDieudonneRealization p K) (h : D.CompatibleWithBaseChange D') :
    D.integral.CompatibleWithBaseChange D'.integral := by
  obtain ⟨c, hc, hn⟩ := h
  let S (G : Tower) := D'.system (G.baseChange (S := K))
  let t (G : Tower) (n : ℕ) : (W' ⊗[W] ((D.system G).M n).X) ≃ₗ[W'] ((S G).M n).X :=
    c (level G n)
  have ht (G : Tower) {m n : ℕ} (i : m ≤ n) (x : ((D.system G).M n).X) :
      t G m (1 ⊗ₜ[W] (D.system G).res i x) = (S G).res i (t G n (1 ⊗ₜ[W] x)) :=
    hn (level G m) (level G n) (G.inclusions.map (homOfLE i)) x
  refine ⟨fun G => LinearEquiv.ofBijective _
    (tensorLimit_bijective (D.system G) (S G) (t G) (ht G)), ?_, ?_⟩
  · intro G x
    constructor
    · exact (S G).ext fun n => (hc (level G n) ((D.system G).ev n x)).1
    · exact (S G).ext fun n => (hc (level G n) ((D.system G).ev n x)).2
  · intro G H f x
    exact (S G).ext fun n => hn (level G n) (level H n) (f.app n) ((D.system H).ev n x)

end Langlands.FiniteDieudonneRealization
