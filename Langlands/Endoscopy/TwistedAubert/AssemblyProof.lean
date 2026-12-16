import Langlands.Endoscopy.TwistedAubert.GLChain
import Langlands.Representation.Aubert.Twisted.OrientationProof

/-! Signed transport commutes with the differential of a cut diagram. -/

namespace Langlands.Endoscopy.TwistedAubert

open Aubert Aubert.Twisted

universe uV

variable {n : ℕ}

private theorem reflect_twice (s : Cuts n) : reflect (reflect s) = s := by
  have h : (roots n).toEmbedding.trans (roots n).toEmbedding = Function.Embedding.refl _ := by
    ext i : 1
    exact Fin.rev_rev i
  rw [reflect, reflect, Finset.map_map, h, Finset.map_refl]

/-- Transport on a homogeneous family has the same component formula after extension by zero. -/
private theorem extend_signedDegree (B : CutComplex.Diagram.{0,uV} (Fin (n - 1)))
    (u : ∀ s : Cuts n, B.Obj (reflect s) ≃ₗ[ℂ] B.Obj s) (k : ℕ) (x : B.Degree k) (s : Cuts n) :
    B.extend k (signedDegree B u k x) s =
      orientationSign (roots n) (reflect s) • u s (B.extend k x (reflect s)) := by
  have hc : (reflect s).card = s.card := Finset.card_map _
  by_cases h : s.card = k
  · rw [B.extend_apply, dite_eq_left h, B.extend_apply, dite_eq_left (hc.trans h)]
    rfl
  · rw [B.extend_apply, dite_eq_right h, B.extend_apply, dite_eq_right (mt (hc.symm.trans ·) h),
      map_zero, smul_zero]

/-- The unsigned transition squares, with the source orientation, give a cochain map. -/
theorem assembly : AssemblyStatement.{uV} := by
  intro n B u square k x
  funext ⟨s, _⟩
  change orientationSign (roots n) (reflect s) •
      u s (B.differential (B.extend k x) (reflect s)) =
    B.differential (B.extend k (signedDegree B u k x)) s
  simp only [B.differential_apply, Finset.sum_apply, map_sum, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (roots n) _ _ fun i => ?_
  have hmem : roots n i ∈ reflect s ↔ i ∈ s := Finset.mem_map' (roots n).toEmbedding
  rw [B.step_apply, B.step_apply]
  by_cases hi : i ∈ s
  · have hr := hmem.mpr hi
    have he : reflect (s.erase i) = (reflect s).erase (roots n i) :=
      Finset.map_erase (roots n).toEmbedding s i
    have hsign := orientationSign_mul_sign (roots n) (reflect s) (roots n i) hr
    rw [show (reflect s).map (roots n).toEmbedding = s from reflect_twice s,
      show roots n (roots n i) = i from Fin.rev_rev i, ← he] at hsign
    have hsub : reflect (s.erase i) ⊆ reflect s :=
      Finset.map_subset_map.mpr (Finset.erase_subset i s)
    rw [ite_eq_left hi, ite_eq_left hr, extend_signedDegree, map_smul, map_smul,
      B.map_apply_congr he.symm (Finset.erase_subset _ _) hsub
        (B.extend k x), square, smul_smul, smul_smul, hsign]
  · rw [ite_eq_right hi, ite_eq_right (mt hmem.mp hi), map_zero, smul_zero]

end Langlands.Endoscopy.TwistedAubert
