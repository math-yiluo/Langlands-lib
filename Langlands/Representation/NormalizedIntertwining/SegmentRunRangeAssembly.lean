import Langlands.Representation.NormalizedIntertwining.SegmentRunEnd

/-!
# Assembly of the argument over arrangements of segment runs

From the single members in order of decreasing exponents to the full segments: the start
invariant, the moves of `exists_reachable` (merges proved here, exchanges as a hypothesis), and
the comparison of ranges at the full segments.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Order

variable {m : ℕ}

/-- Condition (P) for the full segments in their natural order, from the centers. -/
theorem hypP_finRange (D : SegmentData m)
    (ht : ∀ i j : Fin m, i < j →
      -1 < (D.top i - (D.k i : ℝ) / 2) - (D.top j - (D.k j : ℝ) / 2)) :
    D.HypP (fun _ => 0) (List.finRange m) := by
  unfold SegmentData.HypP
  show (List.ofFn fun i : Fin m => i).Pairwise _
  rw [List.pairwise_ofFn]
  intro i j hij
  refine D.not_linked_or_dominates_of_center ⟨D.k i, ?_⟩ ⟨D.k j, ?_⟩ ?_
  · simp [SegmentData.upper, SegmentData.lower, SegmentData.full]
  · simp [SegmentData.upper, SegmentData.lower, SegmentData.full]
  · have h := ht i j hij
    simp only [SegmentData.upper, SegmentData.lower, SegmentData.full, Nat.cast_zero, sub_zero]
    linarith

theorem flatten_itemSrcList_singles (S : List (Fin m × ℕ)) :
    ((S.map SegmentData.singleItem).map itemSrcList).flatten = S := by
  induction S with
  | nil => rfl
  | cons u S ih =>
    simp only [List.map_cons, List.flatten_cons, ih]
    simp [itemSrcList, SegmentData.singleItem, itemLen]

theorem isArrangement_singles {k : Fin m → ℕ} (S : List (Fin m × ℕ)) (hnd : S.Nodup)
    (hmem : ∀ x, x ∈ S ↔ x.2 ≤ k x.1) : IsArrangement k (S.map SegmentData.singleItem) := by
  rw [isArrangement_iff, flatten_itemSrcList_singles]
  refine ⟨fun x hx => ?_, hnd, fun i j hj => (hmem (i, j)).mpr hj⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact ⟨le_rfl, (hmem u).mp hu⟩

end Order

section Assembly

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))
  (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))

local notation "𝕋" => F.canonicalTopologicalData

theorem segmentRunInvariant_endArr_of_eq (t₀ : Fin m → ℂ) {A : List (Fin m × ℕ × ℕ)}
    (hA : IsArrangement k A) (h : A = endArr k)
    (hinv : SegmentRunInvariant.{uF, uV} ψ ν n k π Qi hA w'⁻¹ t₀ (arrY n hA w'⁻¹) (arrY_spec n hA w'⁻¹)) :
    SegmentRunInvariant.{uF, uV} ψ ν n k π Qi (isArrangement_endArr k) w'⁻¹ t₀
      (arrY n (isArrangement_endArr k) w'⁻¹) (arrY_spec n (isArrangement_endArr k) w'⁻¹) := by
  subst h
  exact hinv

set_option maxHeartbeats 8000000 in
/-- The range equality of step 2 at `t₀`, given the exchange moves on the items invariant. -/
theorem segmentRange_of_swapMoves (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (t₀ : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (permutedShape (segmentShape n k) w'⁻¹).length, j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -1 < (t₀ i - t₀ j).re)
    (D : SegmentData m) (hDk : D.k = k) (hDtop : ∀ i, D.top i = (k i : ℝ) / 2 + (t₀ i).re)
    (hswap : ∀ (L R : List (Fin m × ℕ × ℕ)) (x y : Fin m × ℕ × ℕ), ¬ D.Linked x y → x.1 ≠ y.1 →
      ∀ (hA : IsArrangement k (L ++ x :: y :: R)) (hA' : IsArrangement k (L ++ y :: x :: R)),
        SegmentRunInvariantTransfer.{uF, uV} ψ ν n k π Qi w'⁻¹ hA hA' t₀)
    (A₂ : InducedMap 𝕋 (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀)))
      (permutedBlocks (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
        (segmentReversal k) (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))))
      (permutedParameter (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
        (segmentReversal k) (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀)))))
    (hA₂ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') (segmentReversal k)
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))))
      (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))) t₀ A₂)
    (A₃ : InducedMap 𝕋 (permutedShape (segmentShape n k) w'⁻¹)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀))
      (permutedBlocks (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
        segmentReversal k * w') (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (permutedParameter (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
        segmentReversal k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t₀))))
    (hA₃ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (segmentShape n k) w'⁻¹)
        (show Equiv.Perm (Fin (permutedShape (segmentShape n k) w'⁻¹).length) from
          segmentReversal k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks 𝕋 k π)))
      (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) t₀ A₃) :
    (∀ f, ∃ h, ∀ g, inducedEval (A₂ h) g = inducedEval (A₃ f) g) ∧
      (∀ h, ∃ f, ∀ g, inducedEval (A₂ h) g = inducedEval (A₃ f) g) := by
  subst hDk
  have hP : D.HypP (fun _ => 0) (List.finRange m) := hypP_finRange D fun i j hij => by
    rw [hDtop, hDtop]
    have h := hc i j hij
    simp only [Complex.sub_re] at h
    linarith
  obtain ⟨S, hSnd, hSmem, hSpw, hreach⟩ := D.exists_reachable (∑ i, (D.k i + 1 - 0)) (fun _ => 0)
    rfl (fun _ => Nat.zero_le _) (List.finRange m) (List.nodup_finRange m)
    (fun i => by simp) hP
  have hAS : IsArrangement D.k (S.map SegmentData.singleItem) :=
    isArrangement_singles S hSnd fun x => by
      rw [hSmem x]
      exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩
  have hinv₀ := segmentRunInvariant_start.{uF, uV} ψ ν n D.k hcoc htemp π hπ Qi hQi hQv w'⁻¹ t₀ ha S hAS
    (hSpw.imp fun {u v} h => by
      simp only [SegmentData.exponent, hDtop] at h
      linarith)
  have hmove : ∀ (A A' : List (Fin m × ℕ × ℕ)) (hA : IsArrangement D.k A)
      (hA' : IsArrangement D.k A'), D.Move A A' →
        SegmentRunInvariantTransfer.{uF, uV} ψ ν n D.k π Qi w'⁻¹ hA hA' t₀ := by
    intro A A' hA hA' hm
    cases hm with
    | merge L R i lo hi =>
      exact segmentRunInvariant_merge.{uF, uV} ψ ν n D.k π Qi w'⁻¹ hcoc htemp hπ hQi hQv t₀ ha
        L R i lo hi hA hA'
    | swap L R x y hl hne => exact hswap L R x y hl hne hA hA'
  have hend := segmentRunInvariant_of_reachable.{uF, uV} ψ ν n D.k π Qi w'⁻¹ t₀ D hmove hreach hAS hinv₀
  have hO : (List.finRange m).map (D.full fun _ => 0) = endArr D.k := by
    simp [SegmentData.full, endArr]
  have hinv := segmentRunInvariant_endArr_of_eq.{uF, uV} ψ ν n D.k π Qi w' t₀ hend.choose hO
    hend.choose_spec
  exact endRange_eq.{uF, uV} ψ ν n D.k π Qi w' hπ hQi hQv t₀ hinv A₂ hA₂ A₃ hA₃

omit [Fact p.Prime] in
theorem itemSourceOffsets_sub (x : Fin m × ℕ × ℕ) (a b : Fin (itemShape n x).length) :
    (itemSourceOffsets n x a : ℂ) - (itemSourceOffsets n x b : ℂ) = ((b : ℕ) : ℂ) - ((a : ℕ) : ℂ) := by
  unfold itemSourceOffsets
  push_cast
  ring

/-- Presentations of the reversals of all items, regular at their real offsets: the inversion
gaps of a reversal at decreasing offsets are positive. -/
theorem exists_itemPresentations (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation) :
    ∃ Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks 𝕋 n π x)
        (permutedBlocks Fin.revPerm (itemBlocks 𝕋 n π x)) id (permutedParameter Fin.revPerm),
      (∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x)) ∧
      (∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ))) := by
  have h : ∀ x : Fin m × ℕ × ℕ, IsNormalizedHolomorphicAt F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x)
      (fun j => (itemSourceOffsets n x j : ℂ)) := fun x =>
    normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν (itemBlocks 𝕋 n π x) (fun _ => hπ x.1)
      Fin.revPerm _ (fun ij hij => by
        have h1 := ((mem_permutationInversions_iff _ _ _).mp hij).1
        have h1' : ((ij.1 : ℕ) : ℝ) < (ij.2 : ℕ) := by exact_mod_cast h1
        rw [itemSourceOffsets_sub]
        simp only [Complex.sub_re, Complex.natCast_re]
        linarith)
  choose Qi hQi hreg using h
  exact ⟨Qi, hQi, hreg⟩

end Assembly

end Langlands.NormalizedIntertwining
