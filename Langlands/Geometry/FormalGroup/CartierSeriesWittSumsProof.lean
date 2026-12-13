import Langlands.Geometry.FormalGroup.CartierSeriesWittSums
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.RingTheory.WittVector.Teichmuller

/-! # Lifting partial sums through Verschiebung -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries

universe u
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
open WittVector (teichmuller verschiebung)

private def sumsAt (x : WittVector p (Family p R)) (n : ℕ) :=
  ∑ i ∈ Finset.range n, WittVector.map (evaluate p R i).toRingHom x

private theorem limit_first (x : WittVector p (Family p R))
    (hx : WittVector.map (limit p R).toRingHom x = 0) : limit p R (x.coeff 0) = 0 := by
  change (WittVector.map (limit p R).toRingHom x).coeff 0 = 0
  rw [hx, WittVector.zero_coeff]

private theorem peel (x : WittVector p (Family p R))
    (hx : WittVector.map (limit p R).toRingHom x = 0) :
    ∃ z : WittVector p (Family p R), WittVector.map (limit p R).toRingHom z = 0 ∧
      ∀ n, sumsAt x n = teichmuller p (evaluate p R n
        (partialSums (x.coeff 0) (limit_first x hx))) + verschiebung (sumsAt z n) := by
  let t := partialSums (x.coeff 0) (limit_first x hx)
  let b := teichmuller p t + x - teichmuller p (t + x.coeff 0)
  have hb : b.coeff 0 = 0 := by
    change WittVector.constantCoeff b = 0
    unfold b
    rw [map_sub, map_add]
    change (teichmuller p t).coeff 0 + x.coeff 0 - (teichmuller p (t + x.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self]
  let z := WittVector.mk p (fun i => b.coeff (i+1))
  have hz : verschiebung z = b := by
    ext i
    cases i with
    | zero => rw [WittVector.verschiebung_coeff_zero, hb]
    | succ i => rw [WittVector.verschiebung_coeff_succ]; rfl
  refine ⟨z, ?_, ?_⟩
  · apply WittVector.verschiebung_injective
    rw [← WittVector.map_verschiebung, hz, map_zero]
    dsimp only [b]
    rw [map_sub, map_add, hx, add_zero, WittVector.map_teichmuller,
      WittVector.map_teichmuller, map_add, show (limit p R).toRingHom (x.coeff 0) = 0 from
        limit_first x hx, add_zero, sub_self]
  intro n
  induction n with
  | zero => simp [sumsAt, evaluate_partialSums]
  | succ n ih =>
    have he : evaluate p R (n+1) t = evaluate p R n (t + x.coeff 0) := by
      simp only [t, map_add, evaluate_partialSums, Finset.sum_range_succ]
    have hh := congrArg (WittVector.map (evaluate p R n).toRingHom) hz
    dsimp only [b] at hh
    rw [WittVector.map_verschiebung, map_sub, map_add, WittVector.map_teichmuller,
      WittVector.map_teichmuller] at hh
    unfold sumsAt at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, map_add, hh, he]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    abel

private theorem sumsCoord (j : ℕ) (x : WittVector p (Family p R))
    (hx : WittVector.map (limit p R).toRingHom x = 0) :
    ∃ t : Family p R, ∀ n, evaluate p R n t = (sumsAt x n).coeff j := by
  induction j generalizing x with
  | zero =>
    obtain ⟨z, _, h⟩ := peel x hx
    refine ⟨partialSums _ (limit_first x hx), fun n => ?_⟩
    rw [h, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero,
      WittVector.verschiebung_coeff_zero, add_zero]
  | succ j ih =>
    obtain ⟨z, hz, h⟩ := peel x hx
    obtain ⟨t, ht⟩ := ih z hz
    refine ⟨t, fun n => ?_⟩
    rw [h, WittVector.coeff_add_of_disjoint _ _ _ (by
      intro i
      cases i with
      | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
      | succ i => exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _))),
      WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _), zero_add,
      WittVector.verschiebung_coeff_succ, ht]

/-- Assemble the series for the individual Witt coordinates. -/
theorem wittSums (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] : WittSumsStatement p R := by
  intro x hx
  choose t ht using fun j => sumsCoord j x hx
  refine ⟨WittVector.mk p t, fun n => ?_⟩
  ext1 j
  exact ht j n

end Langlands.DieudonneCovectors.CartierSeries
