import Langlands.Endoscopy.Generic.SpectralNeighborhood
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # A coefficient criterion for invariant spectral neighborhoods -/

noncomputable section
open Polynomial IsUltrametricDist
namespace Langlands.Endoscopy.Generic
universe h f k n

namespace SpectralNeighborhood
variable {F : Type f} [NormedField F]
  {ι : Type n} [Fintype ι] [DecidableEq ι]

private theorem coeff_cont (i : ℕ) :
    Continuous (fun a : Matrix ι ι F => a.charpoly.coeff i) := by
  let v := fun (a : Matrix ι ι F) (b : ι × ι) => a b.1 b.2
  have hv : Continuous v := continuous_pi fun b =>
    (continuous_apply b.2).comp (continuous_apply b.1)
  have he := (MvPolynomial.continuous_eval ((Matrix.charpoly.univ F ι).coeff i)).comp hv
  convert he using 1
  funext a
  exact (Matrix.charpoly.univ_coeff_eval₂Hom ι (RingHom.id F) (v a) i).symm

private theorem root_lt {K : Type k} [NormedField K] [IsUltrametricDist K] [NormedAlgebra F K]
    (p : F[X]) (hp : p.Monic) {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ i < p.natDegree, ‖p.coeff i‖ < ε ^ (p.natDegree - i))
    (z : K) (hz : aeval z p = 0) : ‖z‖ < ε := by
  by_contra! he
  have hpos := hε.trans_le he
  let t := fun i => algebraMap F K (p.coeff i) * z ^ i
  have hsmall (i : ℕ) (hi : i < p.natDegree) : ‖t i‖ < ‖z‖ ^ p.natDegree := by
    dsimp [t]
    rw [norm_mul, norm_pow, norm_algebraMap']
    have hc := (hb i hi).trans_le (pow_le_pow_left₀ hε.le he (p.natDegree - i))
    simpa only [← pow_add, Nat.sub_add_cancel hi.le] using
      mul_lt_mul_of_pos_right hc (pow_pos hpos i)
  have hsum (s : Finset ℕ) (hs : ∀ i ∈ s, i < p.natDegree) :
      ‖∑ i ∈ s, t i‖ < ‖z‖ ^ p.natDegree := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, norm_zero]; exact pow_pos hpos _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      exact max_lt (hsmall i (hs i (Finset.mem_insert_self ..)))
        (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  have h := hsum (Finset.range p.natDegree) (fun _ => Finset.mem_range.mp)
  have ha : z ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, t i = 0 := by
    rw [hp.as_sum] at hz
    simpa only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, t] using hz
  rw [eq_neg_of_add_eq_zero_right ha, norm_neg, norm_pow] at h
  exact h.false

end SpectralNeighborhood

open SpectralNeighborhood in
theorem spectralNeighborhood : SpectralNeighborhoodStatement.{h,f,k,n} := by
  intro H _ _ F _ _ ι _ _ ρ hc ε hε
  let n := Fintype.card ι
  let q := fun m => (ρ m - 1).charpoly
  let V := {m | ∀ i < n, ‖(q m).coeff i‖ < ε ^ (n - i)}
  have hv : IsClopen V := by
    have h : V = ⋂ i : Fin n, (fun m => (q m).coeff i) ⁻¹' Metric.ball 0 (ε ^ (n - i.val)) := by
      ext m
      simp only [V, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball,
        dist_zero_right, Fin.forall_iff]
    rw [h]
    exact isClopen_iInter_of_finite fun i => (isClopen_ball _ _).preimage
      ((coeff_cont i).comp (hc.sub continuous_const))
  have hinv (j m : H) : q (j⁻¹ * m * j) = q m := by
    have h : ρ (j⁻¹ * m * j) - 1 = ρ j⁻¹ * (ρ m - 1) * ρ j := by
      rw [map_mul, map_mul, mul_sub, sub_mul, mul_one, ← map_mul ρ (j⁻¹) j,
        inv_mul_cancel, map_one]
    dsimp only [q]
    rw [h, Matrix.charpoly_mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hu (m : H) (hm : IsNilpotent (ρ m - 1)) : m ∈ V := by
    have hq : q m = X ^ n := sub_eq_zero.mp
      (IsNilpotent.eq_zero (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hm))
    intro i hi
    rw [hq, coeff_X_pow, ite_eq_right hi.ne, norm_zero]
    exact pow_pos hε _
  refine ⟨V,hv,fun j m => by simp only [V, Set.mem_ofPred_eq, hinv],
    hu 1 (by rw [map_one, sub_self]; exact IsNilpotent.zero), hu, ?_⟩
  intro K _ _ _ m hm z hz
  have hq : aeval (z - 1) (q m) = 0 := by
    have h := Matrix.charpoly_sub_scalar (ρ m) 1
    rw [map_one] at h
    dsimp only [q]
    rw [h, aeval_comp, map_add, aeval_X, aeval_C, map_one, sub_add_cancel]
    exact hz
  apply root_lt (q m) (Matrix.charpoly_monic _) hε _ _ hq
  rw [show (q m).natDegree = n from Matrix.charpoly_natDegree_eq_dim _]
  exact hm

end Langlands.Endoscopy.Generic
