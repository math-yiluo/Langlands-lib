import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeCase
import Langlands.Representation.NormalizedIntertwining.SegmentRunCombinatorics

/-!
# The items invariant along reachable arrangements

An arrangement is determined by validity of its items and the list of its members in source
order, which must list every member exactly once (`isArrangement_iff`). Moves keep that list up
to order, so they keep arrangements (`Move.isArrangement`). The items invariant is carried along
reachable arrangements by any family of moves on it (`segmentRunInvariant_of_reachable`).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Members

variable {m : ℕ} {k : Fin m → ℕ}

/-- The member at position `r` of item `g` in source order. -/
def srcMap (A : List (Fin m × ℕ × ℕ)) (q : Σ g : Fin A.length, Fin (itemLen A[g])) : Fin m × ℕ :=
  ((A[q.1]).1, (A[q.1]).2.1 + q.2)

theorem ofFn_srcMap (A : List (Fin m × ℕ × ℕ)) :
    (List.ofFn fun q => srcMap A (finSigmaFinEquiv.symm q)) = (A.map itemSrcList).flatten := by
  rw [ofFn_finSigmaFinEquiv_symm]
  congr 1
  refine List.ext_getElem (by simp) fun g h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_map]
  refine List.ext_getElem (by simp [itemSrcList]) fun r hr₁ hr₂ => ?_
  simp [srcMap, itemSrcList]

theorem memberMap_eq_srcMap (A : List (Fin m × ℕ × ℕ))
    (hv : ∀ g : Fin A.length, (A[g]).2.1 ≤ (A[g]).2.2) :
    memberMap A = srcMap A ∘ Equiv.sigmaCongrRight fun _ => Fin.revPerm := by
  funext q
  obtain ⟨g, r⟩ := q
  have h := hv g
  have hr : (r : ℕ) < itemLen A[g] := r.isLt
  refine Prod.ext rfl ?_
  change (A[g]).2.2 - (r : ℕ) = (A[g]).2.1 + ((Fin.revPerm r : Fin (itemLen A[g])) : ℕ)
  rw [Fin.revPerm_apply, Fin.val_rev]
  unfold itemLen at hr ⊢
  omega

/-- An arrangement is a list of valid items whose members, in source order, list every member
of every segment exactly once. -/
theorem isArrangement_iff (A : List (Fin m × ℕ × ℕ)) :
    IsArrangement k A ↔ (∀ x ∈ A, x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ k x.1) ∧
      (A.map itemSrcList).flatten.Nodup ∧
      ∀ (i : Fin m) (j : ℕ), j ≤ k i → (i, j) ∈ (A.map itemSrcList).flatten := by
  rw [← ofFn_srcMap]
  constructor
  · intro hA
    have hv : ∀ g : Fin A.length, (A[g]).2.1 ≤ (A[g]).2.2 := fun g => (hA.valid g).1
    have hm := memberMap_eq_srcMap A hv
    refine ⟨fun x hx => ?_, ?_, fun i j hj => ?_⟩
    · obtain ⟨g, rfl⟩ := List.mem_iff_get.mp hx
      exact hA.valid g
    · have hsrc : Function.Injective (srcMap A) := by
        intro a b hab
        have h : memberMap A ((Equiv.sigmaCongrRight fun _ => Fin.revPerm).symm a) =
            memberMap A ((Equiv.sigmaCongrRight fun _ => Fin.revPerm).symm b) := by
          rw [hm]
          simp only [Function.comp_apply, Equiv.apply_symm_apply]
          exact hab
        exact (Equiv.sigmaCongrRight fun _ => Fin.revPerm).symm.injective (hA.injective h)
      rw [List.nodup_ofFn]
      exact hsrc.comp finSigmaFinEquiv.symm.injective
    · obtain ⟨q, hq⟩ := hA.surjective i j hj
      rw [hm] at hq
      rw [List.mem_ofFn]
      exact ⟨finSigmaFinEquiv (Equiv.sigmaCongrRight (fun _ => Fin.revPerm) q), by simpa using hq⟩
  · rintro ⟨hv, hnd, hmem⟩
    have hv' : ∀ g : Fin A.length, (A[g]).2.1 ≤ (A[g]).2.2 ∧ (A[g]).2.2 ≤ k (A[g]).1 :=
      fun g => hv _ (List.getElem_mem _)
    have hm := memberMap_eq_srcMap A fun g => (hv' g).1
    refine ⟨hv', ?_, fun i j hj => ?_⟩
    · rw [hm]
      rw [List.nodup_ofFn] at hnd
      have hsrc : Function.Injective (srcMap A) := by
        intro a b hab
        have h : srcMap A (finSigmaFinEquiv.symm (finSigmaFinEquiv a)) =
            srcMap A (finSigmaFinEquiv.symm (finSigmaFinEquiv b)) := by
          simp only [Equiv.symm_apply_apply]
          exact hab
        exact finSigmaFinEquiv.injective (hnd h)
      exact hsrc.comp (Equiv.sigmaCongrRight fun _ => Fin.revPerm).injective
    · obtain ⟨q, hq⟩ := List.mem_ofFn.mp (hmem i j hj)
      refine ⟨(Equiv.sigmaCongrRight fun _ => Fin.revPerm).symm (finSigmaFinEquiv.symm q), ?_⟩
      rw [hm]
      simpa using hq

end Members

section Moves

variable {m : ℕ} {k : Fin m → ℕ}

/-- Moves keep arrangements. -/
theorem SegmentData.Move.isArrangement {D : SegmentData m} {A A' : List (Fin m × ℕ × ℕ)}
    (h : D.Move A A') (hA : IsArrangement k A) : IsArrangement k A' := by
  classical
  rw [isArrangement_iff] at hA ⊢
  obtain ⟨hv, hnd, hmem⟩ := hA
  cases h with
  | merge L R i lo hi =>
    have hv1 := hv (i, lo + 1, hi) (by simp)
    have hsrc := flatten_itemSrcList_merge L R i lo hi (by dsimp only at hv1; omega)
    refine ⟨fun x hx => ?_, hsrc ▸ hnd, fun i' j hj => hsrc ▸ hmem i' j hj⟩
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hv x (by simp [hx])
    · dsimp only at hv1 ⊢
      exact ⟨by omega, hv1.2⟩
    · exact hv x (by simp [hx])
  | swap L R x y _ _ =>
    have hp : ((L ++ y :: x :: R).map itemSrcList).flatten.Perm
        ((L ++ x :: y :: R).map itemSrcList).flatten := by
      rw [List.perm_iff_count]
      intro a
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        List.count_append]
      omega
    refine ⟨fun z hz => hv z ?_, hp.nodup_iff.mpr hnd, fun i j hj => hp.mem_iff.mpr (hmem i j hj)⟩
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    tauto

end Moves

section Recursion

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))
  (w₁ : Equiv.Perm (Fin (segmentShape n k).length)) (t₀ : Fin m → ℂ)

/-- The items invariant is carried along reachable arrangements by moves on it. -/
theorem segmentRunInvariant_of_reachable (D : SegmentData m)
    (hmove : ∀ (A A' : List (Fin m × ℕ × ℕ)) (hA : IsArrangement k A)
      (hA' : IsArrangement k A'), D.Move A A' →
        SegmentRunInvariantTransfer.{uF, uV} ψ ν n k π Qi w₁ hA hA' t₀)
    {A₀ A₁ : List (Fin m × ℕ × ℕ)} (h : D.Reachable A₀ A₁) (hA₀ : IsArrangement k A₀)
    (hinv : SegmentRunInvariant.{uF, uV} ψ ν n k π Qi hA₀ w₁ t₀ (arrY n hA₀ w₁) (arrY_spec n hA₀ w₁)) :
    ∃ hA₁ : IsArrangement k A₁,
      SegmentRunInvariant.{uF, uV} ψ ν n k π Qi hA₁ w₁ t₀ (arrY n hA₁ w₁) (arrY_spec n hA₁ w₁) := by
  induction h with
  | refl => exact ⟨hA₀, hinv⟩
  | tail _ hm ih =>
    obtain ⟨hB, hinvB⟩ := ih
    exact ⟨hm.isArrangement hB, hmove _ _ hB _ hm hinvB⟩

end Recursion

end Langlands.NormalizedIntertwining
