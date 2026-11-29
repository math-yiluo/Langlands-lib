import Langlands.Representation.Unitary.OrthogonalHilbertSumFiniteSubmoduleStatement

/-! # Finite support in a projection-stable finite-dimensional submodule -/

set_option autoImplicit false

namespace Langlands.Analysis

universe uIndex uSpace

/-- Orthogonality bounds the number of summands meeting the submodule,
and the Hilbert sum formula then becomes a finite sum of projections. -/
theorem orthogonalHilbertSumFiniteSubmodule :
    OrthogonalHilbertSumFiniteSubmoduleStatement.{uIndex, uSpace} := by
  classical
  intro ι E _ _ _ V _ hV W _ hStable
  let active : Set ι := {i | W ⊓ V i ≠ ⊥}
  have hChoose (i : active) : ∃ w : W, (w : E) ∈ V i.val ∧ w ≠ 0 := by
    obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot i.property
    exact ⟨⟨w, hw.1⟩, hw.2, fun h => hw₀ (congrArg Subtype.val h)⟩
  choose w hw hw₀ using hChoose
  have hIndependent : LinearIndependent ℂ w := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero hw₀ ?_
    intro i j hij
    change inner ℂ (w i : E) (w j : E) = 0
    exact (hV.OrthogonalFamily.isOrtho (fun h => hij (Subtype.ext h))).inner_eq (hw i) (hw j)
  have : Finite active := hIndependent.finite
  let hFinite : active.Finite := Set.toFinite active
  let : Fintype active := hFinite.fintype
  let s := hFinite.toFinset
  have hActive (i : ι) : i ∈ s ↔ W ⊓ V i ≠ ⊥ := hFinite.mem_toFinset
  have hCard : s.card ≤ Module.finrank ℂ W := by
    rw [hFinite.card_toFinset]
    exact hIndependent.fintype_card_le_finrank
  have hSum (x : E) (hx : x ∈ W) : ∑ i ∈ s, (V i).starProjection x = x := by
    let coordinates := hV.linearIsometryEquiv x
    have hCoordinates : HasSum (fun i => (coordinates i : E)) x := by
      simpa [coordinates] using hV.hasSum_linearIsometryEquiv_symm coordinates
    have hProjection (i : ι) : (coordinates i : E) = (V i).starProjection x := by
      have hProjectedSum := (V i).starProjection.hasSum hCoordinates
      have hProjected (j : ι) :
          (V i).starProjection (coordinates j : E) =
            if j = i then (coordinates i : E) else 0 := by
        by_cases hji : j = i
        · subst j
          simp
        · rw [ite_eq_right hji]
          exact (Submodule.starProjection_apply_eq_zero_iff (V i)).mpr
            ((hV.OrthogonalFamily.isOrtho hji).le (coordinates j).property)
      simp only [hProjected] at hProjectedSum
      exact (hasSum_ite_eq i (coordinates i : E)).unique hProjectedSum
    have hSumProjections : HasSum (fun i => (V i).starProjection x) x := by
      simpa only [hProjection] using hCoordinates
    calc
      ∑ i ∈ s, (V i).starProjection x = ∑' i, (V i).starProjection x := by
        symm
        apply tsum_eq_sum (s := s)
        intro i hi
        have hMem : (V i).starProjection x ∈ W ⊓ V i :=
          ⟨hStable i x hx, (V i).starProjection_apply_mem x⟩
        have hBot : W ⊓ V i = ⊥ := by
          by_contra hne
          exact hi ((hActive i).mpr hne)
        simpa only [hBot, Submodule.mem_bot] using hMem
      _ = x := hSumProjections.tsum_eq
  refine ⟨s, hActive, hCard, hSum, le_antisymm ?_ (iSup_le fun _ => inf_le_left)⟩
  intro x hx
  rw [← hSum x hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
    ⟨hStable i x hx, (V i).starProjection_apply_mem x⟩

end Langlands.Analysis
