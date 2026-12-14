import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.RingTheory.Ideal.Basic

/-! # A fixed-vector bound from a regular nilpotent character -/

namespace Langlands.KazhdanPatterson

open Matrix

variable {r : ℕ} {R : Type} [CommRing R]

/-- Lower shift, dual under trace to the sum of the first superdiagonal. -/
def kpWhittakerShift (r : ℕ) (R : Type) [CommRing R] : Matrix (Fin (r+1)) (Fin (r+1)) R :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

namespace WhittakerOrbit

local notation "M" => Matrix (Fin (r+1)) (Fin (r+1)) R
local notation "J" => kpWhittakerShift r R

theorem shift_column (A : M) (i : Fin (r+1)) (j : Fin r) :
    (A * J) i j.castSucc = A i j.succ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
  · simp [kpWhittakerShift]
  · intro k _ h
    have hk : k.val ≠ j.val + 1 := fun e => h (Fin.ext e)
    simp [kpWhittakerShift, hk]
  · simp

private theorem conjugator_eq (A B : Mˣ) (hz : ∀ i, A.val i 0 = B.val i 0)
    (he : A.val * J * A.inv = B.val * J * B.inv) : A = B := by
  let T := A.val * J * A.inv
  have ha : T * A.val = A.val * J := by
    rw [show T = _ from rfl, mul_assoc, A.inv_val, mul_one]
  have hb : T * B.val = B.val * J := by
    unfold T
    rw [he, mul_assoc, B.inv_val, mul_one]
  apply Units.ext
  suffices h : ∀ j i, A.val i j = B.val i j from Matrix.ext fun i j => h j i
  intro j
  induction j using Fin.induction with
  | zero => exact hz
  | succ j ih =>
    intro i
    rw [← shift_column A.val i j, ← shift_column B.val i j, ← ha, ← hb,
      Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [ih k]

private theorem separate (ψ : R → ℂ)
    (hψ : ∀ a b : R, (∀ t, ψ (t * a) = ψ (t * b)) → a = b)
    (A B : M) (h : ∀ X : M, ψ (trace (X * A)) = ψ (trace (X * B))) : A = B := by
  ext i j
  apply hψ
  intro t
  simpa only [Matrix.trace_single_mul, smul_eq_mul] using h (Matrix.single j i t)

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]

private theorem independent {ι X : Type} (T : X → Module.End ℂ V) (w : ι → V)
    (a : ι → X → ℂ) (ha : Function.Injective a) (hw : ∀ i, w i ≠ 0)
    (he : ∀ i x, T x (w i) = a i x • w i) : LinearIndependent ℂ w := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro c hc
    have hs (i : ι) (hi : i ∈ s) : c i = 0 := by
      have hd : a i ≠ a j := fun e => hj (ha e ▸ hi)
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
      have hh := congrArg (T x - a j x • (LinearMap.id : Module.End ℂ V)) hc
      simp only [map_sum, map_smul, map_zero] at hh
      simp only [LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, he, ← sub_smul, smul_smul, Finset.sum_insert hj, sub_self,
        mul_zero, zero_smul, zero_add] at hh
      exact (mul_eq_zero.mp (ih (fun l => c l * (a l x - a j x)) hh i hi)).resolve_right
        (sub_ne_zero.mpr hx)
    rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun i hi => by rw [hs i hi, zero_smul]),
      add_zero] at hc
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (smul_eq_zero.mp hc).resolve_right (hw _)
    exact hs i hi

private def shear (I : Ideal R) (a : Fin (r+1) → Fin r → I) : M :=
  1 + Matrix.of fun i => Fin.cases 0 (fun j => (a i j : R))

end WhittakerOrbit

open WhittakerOrbit

/-- The orbit estimate on a congruence layer modelled by the matrix ring over `R`. -/
def KPWhittakerOrbitBoundStatement : Prop :=
  ∀ (r : ℕ) (R : Type) [CommRing R] (I : Ideal R) [Fintype I],
  let M := Matrix (Fin (r+1)) (Fin (r+1)) R
  ∀ (ψ : R → ℂ), ψ 0 = 1 → (∀ a b : R, (∀ t, ψ (t * a) = ψ (t * b)) → a = b) →
  ∀ (G : Type) [Group G] (N : Subgroup G) (p : N → M), Function.Surjective p →
    (∀ A : M, (∀ i j, (A - 1) i j ∈ I) → ∃ (g : G) (u : Mˣ), u.val = A ∧
      ∀ x : N, ∃ y : N, x.val * g = g * y.val ∧ p y = u.inv * p x * u.val) →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (W : Submodule ℂ V) [FiniteDimensional ℂ W],
    (∀ w, (∀ x : N, p x = 0 → ρ x.val w = w) → w ∈ W) →
    ∀ v : V, v ≠ 0 → (∀ x : N, ρ x.val v = ψ (trace (p x * kpWhittakerShift r R)) • v) →
    Fintype.card I ^ ((r+1)*r) ≤ Module.finrank ℂ W

set_option maxHeartbeats 800000 in
theorem kpWhittakerOrbitBound : KPWhittakerOrbitBoundStatement := by
  classical
  intro r R _ I _ M ψ h0 hψ G _ N p hp hact V _ _ ρ W _ hw v hv he
  let S := Fin (r+1) → Fin r → I
  have hm (a : S) (i j : Fin (r+1)) : (shear I a - 1) i j ∈ I := by
    rw [shear, add_sub_cancel_left, Matrix.of_apply]
    cases j using Fin.cases with
    | zero => simp
    | succ k => simp
  choose g u hu hh using fun a : S => hact _ (hm a)
  let J := kpWhittakerShift r R
  let T := fun a => (u a).val * J * (u a).inv
  let b := fun a (x : N) => ψ (trace (p x * T a))
  have hb : Function.Injective b := by
    intro a a' h
    have ht : T a = T a' := separate ψ hψ _ _ fun X => by
      obtain ⟨x,rfl⟩ := hp X
      exact congrFun h x
    have hd := conjugator_eq (u a) (u a') (fun i => by rw [hu, hu]; simp [shear]) ht
    have hs : shear I a = shear I a' := (hu a).symm.trans ((congrArg Units.val hd).trans (hu a'))
    funext i j
    apply Subtype.ext
    simpa [shear] using congrArg (fun A : M => A i j.succ) hs
  have heig (a : S) (x : N) : ρ x.val (ρ (g a) v) = b a x • ρ (g a) v := by
    obtain ⟨y,hy,hy'⟩ := hh a x
    rw [← Module.End.mul_apply, ← map_mul, hy, map_mul, Module.End.mul_apply, he, map_smul, hy']
    unfold b T J
    rw [mul_assoc (u a).inv, mul_assoc (u a).inv, Matrix.trace_mul_comm (u a).inv,
      mul_assoc (p x), mul_assoc (p x)]
  let w : S → W := fun a => ⟨ρ (g a) v, hw _ fun x hx => by rw [heig]; simp [b, hx, h0]⟩
  have hl : LinearIndependent ℂ w := by
    refine .of_comp W.subtype (independent (fun x : N => ρ x.val) _ b hb ?_ heig)
    intro a h
    apply hv
    simpa [w, ← Module.End.mul_apply, ← map_mul] using congrArg (ρ (g a)⁻¹) h
  simpa [S, Fintype.card_fun, pow_mul, Nat.mul_comm] using hl.fintype_card_le_finrank

end Langlands.KazhdanPatterson
