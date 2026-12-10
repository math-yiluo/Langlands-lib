import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeGaps

/-!
# The merge move on the items invariant, with its holomorphy inputs
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section MergeLists

variable {m : ℕ}

theorem itemTgtList_single (i : Fin m) (lo : ℕ) : itemTgtList (i, lo, lo) = [(i, lo)] := by
  simp [itemTgtList, itemSrcList, itemLen]

theorem tgtList_merge_before (L R : List (Fin m × ℕ × ℕ)) (i : Fin m) (lo hi : ℕ) :
    tgtList (L ++ (i, lo, lo) :: (i, lo + 1, hi) :: R) =
      tgtList L ++ (i, lo) :: (itemTgtList (i, lo + 1, hi) ++ tgtList R) := by
  simp [tgtList, itemTgtList_single]

theorem tgtList_merge_after (L R : List (Fin m × ℕ × ℕ)) (i : Fin m) (lo hi : ℕ) (h : lo ≤ hi) :
    tgtList (L ++ (i, lo, hi) :: R) =
      tgtList L ++ itemTgtList (i, lo + 1, hi) ++ (i, lo) :: tgtList R := by
  have hm : itemTgtList (i, lo, hi) = itemTgtList (i, lo + 1, hi) ++ [(i, lo)] := by
    rw [itemTgtList, ← itemSrcList_merge i lo hi h, List.reverse_append, ← itemTgtList,
      ← itemTgtList, itemTgtList_single]
  simp [tgtList, hm]

theorem mem_itemTgtList_merge (i : Fin m) (lo hi : ℕ) :
    ∀ x ∈ itemTgtList (i, lo + 1, hi), x.1 = i ∧ lo < x.2 := by
  intro x hx
  simp only [itemTgtList, itemSrcList, List.mem_reverse, List.mem_map, List.mem_range'] at hx
  obtain ⟨j, ⟨r, -, rfl⟩, rfl⟩ := hx
  exact ⟨rfl, by dsimp only; omega⟩

end MergeLists

section Merge

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))
  (w₁ : Equiv.Perm (Fin (segmentShape n k).length))

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 4000000 in
/-- The merge move on the items invariant, under hypothesis (a) at `t₀`. -/
theorem segmentRunInvariant_merge (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (t₀ : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (permutedShape (segmentShape n k) w₁).length, j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) j₁ -
        permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t₀) j₂).re)
    (L R : List (Fin m × ℕ × ℕ)) (i : Fin m) (lo hi : ℕ)
    (hA : IsArrangement k (L ++ (i, lo, lo) :: (i, lo + 1, hi) :: R))
    (hA' : IsArrangement k (L ++ (i, lo, hi) :: R)) :
    SegmentRunInvariantTransfer.{uF, uV} ψ ν n k π Qi w₁ hA hA' t₀ := by
  have hle : lo ≤ hi := by
    have h := ((isArrangement_iff _).mp hA).1 (i, lo + 1, hi) (by simp)
    dsimp only at h
    omega
  have hYS := exists_merge_YS.{uF, uV} ψ ν n k hcoc htemp π hπ w₁ hA hA'
    (tgtList_merge_before L R i lo hi) (tgtList_merge_after L R i lo hi hle)
    (mem_itemTgtList_merge i lo hi) t₀
  have hZ := exists_segLine_restricted.{uF, uV} n k ψ ν hcoc htemp π hπ w₁
    ((show Equiv.Perm (Fin (permutedShape (segmentShape n k) w₁).length) from
      swapTau n k w₁ hA hA') * arrY n hA w₁) t₀ ha
  exact segmentRunInvariant_sameSource.{uF, uV} ψ ν n k π Qi w₁ hA hA'
    (flatten_itemSrcList_merge L R i lo hi hle) hcoc (fun j => ⟨(hπ j).1, (hπ j).2.1⟩) t₀ hQi hQv
    hYS.choose hYS.choose_spec hZ.choose hZ.choose_spec.1 hZ.choose_spec.2

end Merge

end Langlands.NormalizedIntertwining
