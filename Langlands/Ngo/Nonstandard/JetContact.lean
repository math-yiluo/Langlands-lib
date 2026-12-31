import Langlands.Ngo.Nonstandard.MovingJet
import Langlands.Endoscopy.Weighted.IndependentComplement
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.PowerSeries.Order

/-! # The coheight of jets with multiple contact -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

universe u
open AlgebraicGeometry MvPolynomial Order
open Langlands.AffineJet Langlands.Endoscopy.Weighted
open scoped ENat Classical

namespace Langlands.Ngo.Nonstandard.MovingJet

variable {K Ω J : Type u} [Field K] [Field Ω] {N : ℕ}

/-- At a point of coheight at most one, deleting at most one variable
leaves an algebraically independent tuple. -/
theorem independent_of_low [Algebra K Ω] (y : J × Fin N → Ω)
    (h : coheight (point (algebraMap K Ω) y) < 2) : IndependentComplement K y := by
  let F := (aeval (R := K) y).toRingHom
  let P := RingHom.ker F
  have : P.IsPrime := RingHom.ker_isPrime F
  have hh : P.height < 2 := (idealHeight_eq_coheight (.of (MvPolynomial (J × Fin N) K))
    (point (algebraMap K Ω) y)).trans_lt h
  by_cases hz : P = ⊥
  · left
    exact (RingHom.injective_iff_ker_eq_bot F).mpr hz
  have h1 : P.height = 1 := by
    have hne : P.height ≠ 0 := mt Ideal.height_eq_zero_iff_eq_bot.mp hz
    lift P.height to ℕ using ne_top_of_lt hh with m hm
    norm_cast at hh hne ⊢
    omega
  obtain ⟨g, hg⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h1).principal
  have hgn : g ≠ 0 := by
    intro he
    apply hz
    simpa [he] using hg
  have hv : g.vars.Nonempty := by
    by_contra! he
    have hc := vars_eq_empty_iff_eq_C.mp he
    have hm : g ∈ P := by rw [hg]; exact Ideal.subset_span (by simp)
    apply hgn
    change aeval y g = 0 at hm
    rw [hc, aeval_C, map_eq_zero] at hm
    rw [hc, hm, map_zero]
  obtain ⟨i, hi⟩ := hv
  right
  refine ⟨i, algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  let j : {j // j ≠ i} → J × Fin N := Subtype.val
  have hp' : rename j p ∈ P := by
    change aeval y (rename j p) = 0
    rw [aeval_rename]
    exact hp
  rw [hg, Ideal.mem_span_singleton] at hp'
  obtain ⟨q, hq⟩ := hp'
  by_contra hn
  have hqn : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hn ((rename_injective j Subtype.val_injective) (hq.trans (map_zero _).symm))
  have hmem : i ∈ (rename j p).vars := by
    rw [hq, vars_def, Multiset.mem_toFinset, degrees_mul_eq hgn hqn, Multiset.mem_add]
    exact Or.inl (by simpa only [vars_def, Multiset.mem_toFinset] using hi)
  obtain ⟨a, _, ha⟩ := mem_vars_rename j p hmem
  exact a.2 ha

/-- Evaluate the equation on a formal arc over the extension field. -/
def onArc (φ : K →+* Ω) (a : J → PowerSeries Ω) (f : MvPolynomial J K) : PowerSeries Ω :=
  eval₂Hom (PowerSeries.C.comp φ) a f

theorem value_onArc (φ : K →+* Ω) (a : J → PowerSeries Ω) (f : MvPolynomial J K) :
    PowerSeries.coeff 0 (onArc φ a f) = eval₂Hom φ (fun i => PowerSeries.coeff 0 (a i)) f := by
  have he : PowerSeries.constantCoeff.comp (eval₂Hom (PowerSeries.C.comp φ) a) =
      eval₂Hom φ (fun i => PowerSeries.constantCoeff (a i)) := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact DFunLike.congr_fun he f

theorem velocity_onArc [Fintype J] (φ : K →+* Ω) (a : J → PowerSeries Ω) (f : MvPolynomial J K) :
    PowerSeries.coeff 1 (onArc φ a f) =
      ∑ i, eval₂Hom φ (fun j => PowerSeries.coeff 0 (a j)) (pderiv i f) * PowerSeries.coeff 1 (a i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [onArc]
  | add f g hf hg =>
    unfold onArc at *
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    have mul (p q : PowerSeries Ω) : PowerSeries.coeff 1 (p * q) =
        PowerSeries.coeff 0 p * PowerSeries.coeff 1 q +
          PowerSeries.coeff 1 p * PowerSeries.coeff 0 q := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp
    have hm : onArc φ a (f * X j) = onArc φ a f * a j := by simp [onArc]
    rw [hm, mul, hf, value_onArc, Finset.sum_mul]
    simp only [pderiv_mul, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [pderiv_X, Pi.single_apply]

/-- A multiple intersection with a squarefree equation costs at least
two conditions, including in arbitrary longer truncations of the arc. -/
theorem coheight_of_contact [Fintype J] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (φ : K →+* Ω) (a : J → PowerSeries Ω) {f : MvPolynomial J K} (hf : Squarefree f)
    (hm : 2 ≤ (onArc φ a f).order) (hN : 2 ≤ N) :
    2 ≤ coheight (point φ (fun j : J × Fin N => PowerSeries.coeff j.2.val (a j.1))) := by
  let : Algebra K Ω := φ.toAlgebra
  let x := fun i => PowerSeries.coeff 0 (a i)
  let v := fun i => PowerSeries.coeff 1 (a i)
  let y := fun j : J × Fin N => PowerSeries.coeff j.2.val (a j.1)
  by_contra! h
  have hi := independent_of_low (K := K) y h
  let u : J ⊕ J → J × Fin N := Sum.elim (fun j => (j, ⟨1, hN⟩)) (fun j => (j, ⟨0, by omega⟩))
  have hu : Function.Injective u := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · have := congrArg (fun x : J × Fin N => x.2.val) h
      exact absurd this (by decide : (1 : ℕ) ≠ 0)
    · have := congrArg (fun x : J × Fin N => x.2.val) h
      exact absurd this (by decide : (0 : ℕ) ≠ 1)
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  have he : y ∘ u = Sum.elim v x := by funext j; cases j <;> rfl
  have hc := hi.comp u hu
  rw [he] at hc
  have hz : aeval x f = 0 := (value_onArc φ a f).symm.trans
    (PowerSeries.coeff_of_lt_order 0 (lt_of_lt_of_le (by norm_num) hm))
  exact IndependentComplement.simple p hc hf hz ((velocity_onArc φ a f).symm.trans
    (PowerSeries.coeff_of_lt_order 1 (lt_of_lt_of_le (by norm_num) hm)))

end Langlands.Ngo.Nonstandard.MovingJet
