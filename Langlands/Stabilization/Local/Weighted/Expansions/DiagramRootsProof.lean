import Langlands.Stabilization.Local.Weighted.Expansions.DiagramRoots
import Langlands.Stabilization.Local.Weighted.Expansions.IsogenyProof

/-! # Comparison of root numerators for a diagram -/

open Filter Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.LogGerm DiagramCentersProof
open scoped Classical

namespace Langlands.Stabilization.Local.Weighted.Expansions
namespace DiagramRoots

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}

lemma restriction (c : DiagramRootCover C) (a : A.I) :
    ∃ α : D.I, ∀ z : G.Y, D'.datum.root' (C.firstIndex a) (T.π (C.g z)) =
      P.multiplier a • diagramRestriction C α z := by
  have h (z : G.Y) : D'.datum.root' (C.firstIndex a) (T.π (C.g z)) =
      P.multiplier a • ((P.row a).secondRootFactor • diagramRestriction C (P.ambient a) z) := by
    rw [C.first, DiagramRootTable.multiplier, diagramRootSum]
    simp only [twist_pow_fixed (g_fixed C z), Finset.sum_const, Finset.card_range,
      diagramRestriction, LinearMap.comp_apply, nsmul_eq_mul]
    change _ * (_ * D.datum.root' (P.ambient a) (C.g z)) = _
    push_cast
    ring
  by_cases hr : P.row a = .typeTwoMinus
  · obtain ⟨o, ho, _, hm⟩ := c.row a
    obtain ⟨β, hβ⟩ := hm.mpr (by simp [hr])
    refine ⟨β, fun z => ?_⟩
    rw [h, hβ, ho, hr]
    simp [DiagramRootCase.secondRootFactor]
  · have h1 : (P.row a).secondRootFactor = 1 := by
      cases hv : P.row a <;> simp_all only [DiagramRootCase.secondRootFactor, not_true_eq_false]
    exact ⟨P.ambient a, fun z => by rw [h, h1, one_smul]⟩

variable {I K : Type} [Fintype I] [Fintype K] {M : K → I → ℤ} {L : I → K → ℤ} {d : ℕ}

private lemma comp (h : ∀ i, pullChar M (L i) = Pi.single i (d : ℤ))
    {F : Type*} [Field F] (a : Torus F I) : torusMap L (torusMap M a) = a ^ d := by
  funext i
  change eval (L i) (torusMap M a) = a i ^ d
  rw [eval_torusMap, h, eval, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private lemma pull_injective (hd : 0 < d) (h : ∀ k, pullChar L (M k) = Pi.single k (d : ℤ)) :
    Function.Injective (pullReal M) := by
  have hf (x : K → ℝ) (j : K) : pullReal L (pullReal M x) j = (d : ℝ) * x j := by
    change (∑ i, (L i j : ℝ) * ∑ k, (M k i : ℝ) * x k) = _
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have he (k : K) : ∑ i, (L i j : ℝ) * (M k i : ℝ) =
        ((Pi.single k (d : ℤ) : K → ℤ) j : ℝ) := by
      rw [← h]
      simp [pullChar]
    simp_rw [he]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · simp
  intro x y hxy
  funext j
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hd.ne')
  rw [← hf, ← hf, hxy]

omit [Fintype K] in
private lemma continuous_torus {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : K → I → ℤ) : Continuous (torusMap (F := F) M) := by
  apply continuous_pi
  intro k
  change Continuous (fun a : Torus F I => ∏ i, a i ^ M k i)
  fun_prop

end DiagramRoots

open DiagramRoots

/-- Scaled roots and lattice classes in the coordinates of a diagram. -/
theorem diagramRoots : DiagramRootsStatement := by
  intro D D' E A B H G T P C c
  refine ⟨restriction c, ?_⟩
  intro F _ _ _ _ _ I K _ _ y y' M L d N hd hN hdiv hy hML hLM S S' b
  have hR := pull_injective hd hLM
  have hcast (m : K → ℤ) : pullReal M (fun k => (m k : ℝ)) = fun i => (b m i : ℝ) := by
    funext i
    change (∑ k, (M k i : ℝ) * (m k : ℝ)) = (pullChar M m i : ℝ)
    simp [pullChar]
  have hb : Function.Injective b := by
    intro m m' hm
    have hh : (fun i => (m i : ℝ)) = (fun i => (m' i : ℝ)) :=
      hR (by rw [hcast, hcast, hm])
    funext i
    exact Int.cast_injective (congrFun hh i)
  have hS (m : K → ℤ) (hm : m ∈ S') : b m ∈ S := by
    simp only [S', targetNumerators, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_range] at hm
    simp only [S, sourceNumerators, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_range]
    refine ⟨fun h => hm.1 (hb (h.trans (map_zero b).symm)), ?_⟩
    obtain ⟨_, a, rfl⟩ := hm
    obtain ⟨α, hα⟩ := restriction c a
    refine ⟨α, ?_⟩
    have he : b (fun k => D'.datum.root' (C.firstIndex a) (y' k)) =
        P.multiplier a • (fun i => diagramRestriction C α (y i)) := by
      funext i
      change (∑ k, M k i * D'.datum.root' (C.firstIndex a) (y' k)) =
        P.multiplier a • diagramRestriction C α (y i)
      rw [← hα, hy, map_sum]
      simp
    rw [map_nsmul, he, smul_smul, Nat.div_mul_cancel (hdiv a)]
  obtain ⟨_, _, e, he, hr⟩ := isogeny F I K (torusMap M) (torusMap L) d hd
    (continuous_torus M) (continuous_torus L) (comp hML) (comp hLM)
  obtain ⟨hj, hsub⟩ := hr b (pullReal M) hR hcast
  refine ⟨hb, hS, hj, e, he, fun n J => ?_⟩
  obtain ⟨hclass, _, hu⟩ := hsub S S' (fun m hm => ⟨hS m hm, eval_torusMap M m⟩) n J
  exact ⟨hclass, hu N hN⟩

end Langlands.Stabilization.Local.Weighted.Expansions
