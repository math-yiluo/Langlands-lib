import Langlands.Representation.GLHighestWeight.DeterminantTwist
import Langlands.Group.InternalPolarFactors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.Submonoid.Finite

/-! # Irreducibility of the polynomial highest-weight model on the unitary group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Matrix Langlands.Representation.GLHighestWeight
open scoped Classical ComplexOrder Polynomial

private theorem infinite_normOne_complex : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  let c (t : ℝ) : ℂ := ((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I)
  have hne (t : ℝ) : (t : ℂ) - Complex.I ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    norm_num at he
  have hnorm (t : ℝ) : ‖c t‖ = 1 := by
    have hs : star ((t : ℂ) + Complex.I) = (t : ℂ) - Complex.I := by
      rw [Complex.star_def, map_add, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
    have he := congrArg norm hs
    rw [norm_star] at he
    change ‖((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I)‖ = 1
    rw [norm_div, he, div_self (norm_ne_zero_iff.mpr (hne t))]
  have hinj : Function.Injective c := by
    intro t u h
    have he := (div_eq_div_iff (hne t) (hne u)).mp h
    have hm : (2 * Complex.I) * ((u : ℂ) - (t : ℂ)) = 0 := by linear_combination he
    exact Complex.ofReal_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))).symm
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨t, rfl⟩; exact hnorm t)

variable {r : ℕ} (e : Fin r → ℕ)
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "V" => (Fin (hwDim (fun _ : Unit => e)) → ℂ)
local notation "H" => hwEval (fun _ : Unit => e)

private theorem stable_hwEval_single_diagonal (S : Submodule ℂ V)
    (hS : ∀ g ∈ Matrix.unitaryGroup (Fin r) ℂ, ∀ v ∈ S, (H) (fun _ => g) *ᵥ v ∈ S)
    (j : Fin r) (t : ℂ) (v : V) (hv : v ∈ S) :
    (H) (fun _ => Matrix.diagonal (Pi.mulSingle j t : Fin r → ℂ)) *ᵥ v ∈ S := by
  by_contra hn
  obtain ⟨ℓ, hℓ, hSℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let g : Matrix (Fin r) (Fin r) ℂ[X] := Matrix.diagonal (Pi.mulSingle j Polynomial.X)
  let w := (H) (fun _ => g) *ᵥ fun i => Polynomial.C (v i)
  let p := ∑ i, Polynomial.C (ℓ (Pi.single i (1 : ℂ))) * w i
  have he (z : ℂ) : p.eval z = ℓ ((H) (fun _ => Matrix.diagonal (Pi.mulSingle j z : Fin r → ℂ)) *ᵥ v) := by
    let f := (Polynomial.evalRingHom z : ℂ[X] →+* ℂ)
    have hg : g.map f = Matrix.diagonal (Pi.mulSingle j z : Fin r → ℂ) := by
      rw [show g.map f = f.mapMatrix g from rfl, RingHom.mapMatrix_apply]
      ext a b
      by_cases hab : a = b
      · subst b
        by_cases haj : a = j <;> simp [g, f, haj]
      · simp [g, f, Matrix.diagonal_apply_ne _ hab]
    have hw : (fun i => f (w i)) = (H) (fun _ => Matrix.diagonal (Pi.mulSingle j z : Fin r → ℂ)) *ᵥ v := by
      funext i
      change f (((H) (fun _ => g) *ᵥ (fun l => Polynomial.C (v l))) i) = _
      rw [RingHom.map_mulVec, ← hwEval_map, hg]
      exact congrArg (fun y : V => ((H) (fun _ => Matrix.diagonal (Pi.mulSingle j z : Fin r → ℂ)) *ᵥ y) i)
        (funext fun l => Polynomial.eval_C)
    change f p = _
    rw [show p = ∑ i, Polynomial.C (ℓ (Pi.single i (1 : ℂ))) * w i from rfl, map_sum]
    have hx : (fun i => f (w i)) = ∑ i, f (w i) • Pi.single i (1 : ℂ) := by
      ext i
      simp [Pi.single_apply]
    rw [← hw, hx, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_smul, smul_eq_mul, mul_comm, show f (Polynomial.C _) = _ from Polynomial.eval_C]
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine infinite_normOne_complex.mono fun z hz => ?_
    have hunit : Matrix.diagonal (Pi.mulSingle j z : Fin r → ℂ) ∈ Matrix.unitaryGroup (Fin r) ℂ := by
      change Matrix.diagonal (Pi.mulSingle j z : Fin r → ℂ) ∈ unitary M
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff_star_mul_self]
      funext a
      rw [Pi.mul_apply, Pi.star_apply]
      by_cases ha : a = j
      · subst a
        change ‖z‖ = 1 at hz
        rw [Pi.mulSingle_eq_same, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
        rfl
      · rw [Pi.mulSingle_eq_of_ne ha, star_one, one_mul]
        rfl
    have hm := Submodule.mem_map_of_mem (f := ℓ) (hS _ hunit _ hv)
    rw [hSℓ, Submodule.mem_bot] at hm
    exact (he z).trans hm
  exact hℓ ((he t).symm.trans (by rw [hp, Polynomial.eval_zero]))

set_option maxHeartbeats 600000 in
/-- A subspace stable under the unitary group is invariant under every invertible matrix in
the polynomial highest-weight model. -/
theorem stable_hwEval_single_of_unitary (S : Submodule ℂ V)
    (hS : ∀ g ∈ Matrix.unitaryGroup (Fin r) ℂ, ∀ v ∈ S, (H) (fun _ => g) *ᵥ v ∈ S)
    (g : M) (hg : IsUnit g) (v : V) (hv : v ∈ S) : (H) (fun _ => g) *ᵥ v ∈ S := by
  let K : Submonoid M :=
    { carrier := {a | ∀ w ∈ S, (H) (fun _ => a) *ᵥ w ∈ S}
      one_mem' := by
        intro w hw
        change (H) (1 : Unit → M) *ᵥ w ∈ S
        rwa [hwEval_one, one_mulVec]
      mul_mem' := by
        intro a b ha hb w hw
        change (H) ((fun _ : Unit => a) * (fun _ : Unit => b) : Unit → M) *ᵥ w ∈ S
        rw [hwEval_mul, ← mulVec_mulVec]
        exact ha _ (hb w hw) }
  let T := K.comap (Matrix.diagonalRingHom (Fin r) ℂ).toMonoidHom
  have hdiag (d : Fin r → ℂ) : Matrix.diagonal d ∈ K :=
    show d ∈ T from Submonoid.pi_mem_of_mulSingle_mem d fun j =>
      fun w hw => stable_hwEval_single_diagonal e S hS j (d j) w hw
  let G : Subgroup Mˣ := ⊤
  obtain ⟨u, a, -, -, hu, ha, he⟩ := Langlands.Group.InternalPolarFactors.exists_unitary_posDef_factors G
    ⟨∅, fun _ => by simp [G]⟩ (fun _ _ => by trivial) hg.unit (by trivial)
  let b := ha.isHermitian.eigenvectorUnitary
  have haK : a.val ∈ K := by
    rw [ha.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    exact K.mul_mem (K.mul_mem (hS _ b.property) (hdiag _)) (hS _ (Unitary.star_mem b.property))
  have hgK : g ∈ K := by
    rw [← hg.unit_spec, he, Units.val_mul]
    exact K.mul_mem (hS _ hu) haK
  exact hgK v hv

/-- The polynomial highest-weight model of a single factor restricts irreducibly to the
compact unitary group. -/
theorem irreducible_hwEval_single_unitary (S : Submodule ℂ V)
    (hS : ∀ g ∈ Matrix.unitaryGroup (Fin r) ℂ, ∀ v ∈ S, (H) (fun _ => g) *ᵥ v ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  apply hwEval_irreducible (fun _ : Unit => e) S
  intro g hg v hv
  have he : (fun _ : Unit => g ()) = g := by funext i; cases i; rfl
  rw [← he]
  exact stable_hwEval_single_of_unitary e S hS (g ()) (hg ()) v hv

end Langlands.Shimura
