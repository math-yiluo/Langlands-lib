import Langlands.Representation.NormalizedIntertwining.SegmentRunHolomorphy

/-!
# The inversions of a merge

Moving one element `a` of a list past a block `M` that follows it inverts exactly the pairs
`(a, x)` with `x ∈ M` (`merge_inversion`).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section ListInversion

variable {α : Type*}

/-- If `l'` is `l` with `a` moved past the block `M` following it, the index map of equal
entries inverts only pairs `(a, x)`, `x ∈ M`. -/
theorem merge_inversion {Lt M Rt : List α} {a : α} {l l' : List α}
    (hl : l = Lt ++ a :: (M ++ Rt)) (hl' : l' = Lt ++ M ++ a :: Rt) (hnd : l'.Nodup)
    (f : Fin l.length → Fin l'.length) (hf : ∀ p : Fin l.length, l'[(f p : ℕ)] = l[(p : ℕ)])
    {p₁ p₂ : Fin l.length} (h12 : p₁ < p₂) (hf12 : f p₂ < f p₁) :
    l[(p₁ : ℕ)] = a ∧ l[(p₂ : ℕ)] ∈ M := by
  subst hl hl'
  have hidx : ∀ (p : Fin (Lt ++ a :: (M ++ Rt)).length) (i : ℕ)
      (hi : i < (Lt ++ M ++ a :: Rt).length),
      (Lt ++ M ++ a :: Rt)[i] = (Lt ++ a :: (M ++ Rt))[(p : ℕ)] → (f p : ℕ) = i :=
    fun p i hi h => (hnd.getElem_inj_iff).mp ((hf p).trans h.symm)
  have hlen : (Lt ++ a :: (M ++ Rt)).length = Lt.length + 1 + M.length + Rt.length := by
    simp only [List.length_append, List.length_cons]
    omega
  have key : ∀ p : Fin (Lt ++ a :: (M ++ Rt)).length,
      ((p : ℕ) < Lt.length ∧ (f p : ℕ) = p) ∨ ((p : ℕ) = Lt.length ∧ (f p : ℕ) = Lt.length + M.length) ∨
      (Lt.length < p ∧ (p : ℕ) ≤ Lt.length + M.length ∧ (f p : ℕ) = p - 1) ∨
      (Lt.length + M.length < p ∧ (f p : ℕ) = p) := by
    intro p
    have hp : (p : ℕ) < Lt.length + 1 + M.length + Rt.length := by
      have := p.isLt
      omega
    rcases lt_trichotomy (p : ℕ) Lt.length with h | h | h
    · refine Or.inl ⟨h, hidx p p (by simp only [List.length_append, List.length_cons]; omega) ?_⟩
      simp only [List.getElem_append, List.getElem_cons, List.length_append]
      split_ifs <;> first | rfl | omega
    · refine Or.inr (Or.inl ⟨h, hidx p (Lt.length + M.length)
        (by simp only [List.length_append, List.length_cons]; omega) ?_⟩)
      simp only [List.getElem_append, List.getElem_cons, List.length_append]
      split_ifs <;> first | rfl | omega
    · rcases le_or_gt (p : ℕ) (Lt.length + M.length) with h' | h'
      · refine Or.inr (Or.inr (Or.inl ⟨h, h', hidx p (p - 1)
          (by simp only [List.length_append, List.length_cons]; omega) ?_⟩))
        simp only [List.getElem_append, List.getElem_cons, List.length_append]
        split_ifs <;> first | rfl | omega | (congr 1; omega)
      · refine Or.inr (Or.inr (Or.inr ⟨h', hidx p p
          (by simp only [List.length_append, List.length_cons]; omega) ?_⟩))
        simp only [List.getElem_append, List.getElem_cons, List.length_append]
        split_ifs <;> first | rfl | omega | (congr 1; omega)
  have h12' : (p₁ : ℕ) < p₂ := h12
  have hf12' : (f p₂ : ℕ) < f p₁ := hf12
  have hp₁ : (p₁ : ℕ) = Lt.length ∧ Lt.length < p₂ ∧ (p₂ : ℕ) ≤ Lt.length + M.length := by
    rcases key p₁ with h | h | h | h <;> rcases key p₂ with h' | h' | h' | h' <;> omega
  refine ⟨?_, ?_⟩
  · simp only [List.getElem_append, List.getElem_cons]
    split_ifs <;> first | rfl | omega
  · have hp2 := p₂.isLt
    simp only [List.getElem_append, List.getElem_cons]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · exact List.getElem_mem _
    · omega

/-- The same for lists of values of functions on `Fin N`. -/
theorem merge_inversion_ofFn {N : ℕ} {Lt M Rt : List α} {a : α} (g g' : Fin N → α)
    (hl : List.ofFn g = Lt ++ a :: (M ++ Rt)) (hl' : List.ofFn g' = Lt ++ M ++ a :: Rt)
    (hnd : (List.ofFn g').Nodup) (τ : Fin N → Fin N) (hτ : ∀ p, g' (τ p) = g p)
    {p₁ p₂ : Fin N} (h12 : p₁ < p₂) (hτ12 : τ p₂ < τ p₁) : g p₁ = a ∧ g p₂ ∈ M := by
  have h := merge_inversion (l := List.ofFn g) (l' := List.ofFn g') hl hl' hnd
    (fun q => ⟨τ ⟨q, by simpa using q.2⟩, by simp⟩)
    (fun q => by simp [hτ])
    (p₁ := ⟨p₁, by simp⟩) (p₂ := ⟨p₂, by simp⟩) h12 hτ12
  simpa using h

end ListInversion

section Members

variable {m : ℕ} (n : Fin m → ℕ) {k : Fin m → ℕ}

/-- The members of an item in the order of the arrangement (increasing exponents). -/
def itemTgtList (x : Fin m × ℕ × ℕ) : List (Fin m × ℕ) := (itemSrcList x).reverse

/-- The members of an arrangement in its order. -/
def tgtList (A : List (Fin m × ℕ × ℕ)) : List (Fin m × ℕ) := (A.map itemTgtList).flatten

/-- The member at a position of the flattened arrangement. -/
def arrMember {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)
    (q : Fin ((arrShape n hA).flatten (arrRefinement n hA)).length) : Fin m × ℕ :=
  ((arrPosition n hA q).1, ((arrPosition n hA q).2 : ℕ))

theorem ofFn_arrMember {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) :
    List.ofFn (arrMember n hA) = tgtList A := by
  let F := arrMember n hA
  have h := ofFn_flattenBlockEquiv_symm (arrShape n hA) (arrRefinement n hA)
    (fun q => F ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA) q))
  have hF : (fun k => F ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)
      (((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)).symm k))) = F :=
    funext fun k => congrArg F (Equiv.apply_symm_apply _ k)
  rw [hF] at h
  change List.ofFn F = _
  rw [h]
  unfold tgtList
  congr 1
  refine List.ext_getElem (by simp) fun g h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_map]
  have hg : g < A.length := by simpa using h₁
  have hv := hA.valid ⟨g, hg⟩
  refine List.ext_getElem ?_ fun r hr₁ hr₂ => ?_
  · rw [List.length_ofFn, itemTgtList, List.length_reverse, itemSrcList, List.length_map,
      List.length_range']
    rfl
  rw [List.getElem_ofFn]
  have hr : r < itemLen A[g] := by simpa using hr₁
  change ((arrPosition n hA ((arrShape n hA).flattenBlockEquiv (arrRefinement n hA)
      ⟨⟨g, hg⟩, ⟨r, hr⟩⟩)).1, ((arrPosition n hA ((arrShape n hA).flattenBlockEquiv
      (arrRefinement n hA) ⟨⟨g, hg⟩, ⟨r, hr⟩⟩)).2 : ℕ)) = _
  rw [arrPosition_flattenBlockEquiv]
  simp only [itemTgtList, List.getElem_reverse, itemSrcList, List.getElem_map,
    List.getElem_range']
  refine Prod.ext rfl ((memberEquiv_snd hA _).trans ?_)
  simp only [List.length_map, List.length_range', Fin.getElem_fin] at hv ⊢
  unfold itemLen at hr ⊢
  omega

/-- The member at a segment-indexed position of the flattened arrangement. -/
def segMember {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) (p : Fin (∑ i, (k i + 1))) :
    Fin m × ℕ :=
  arrMember n hA (Fin.cast (flatten_arrShape_length n hA).symm p)

theorem ofFn_segMember {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) :
    List.ofFn (segMember n hA) = tgtList A := by
  rw [← ofFn_arrMember n hA, List.ofFn_congr (flatten_arrShape_length n hA)]
  rfl

theorem nodup_ofFn_segMember {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) :
    (List.ofFn (segMember n hA)).Nodup := by
  rw [List.nodup_ofFn]
  intro a b hab
  have h1 : (arrPosition n hA (Fin.cast (flatten_arrShape_length n hA).symm a)).1 =
      (arrPosition n hA (Fin.cast (flatten_arrShape_length n hA).symm b)).1 :=
    congrArg Prod.fst hab
  have h2 : ((arrPosition n hA (Fin.cast (flatten_arrShape_length n hA).symm a)).2 : ℕ) =
      (arrPosition n hA (Fin.cast (flatten_arrShape_length n hA).symm b)).2 :=
    congrArg Prod.snd hab
  have h := (arrPosition n hA).injective (Sigma.ext h1 ((Fin.heq_ext_iff (by rw [h1])).mpr h2))
  exact Fin.ext (by simpa using congrArg Fin.val h)

theorem segMember_spec {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)
    (p : Fin (∑ i, (k i + 1))) :
    (arrPerm n hA)⁻¹ p = segmentPosition k
      (arrPosition n hA (Fin.cast (flatten_arrShape_length n hA).symm p)) := by
  have h := arrPerm_spec n hA (Fin.cast (flatten_arrShape_length n hA).symm p)
  rw [Equiv.symm_apply_eq] at h
  rw [← h]
  rfl

variable {A A' : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) (hA' : IsArrangement k A')

/-- The member permutation `arrPerm A' * (arrPerm A)⁻¹` moves every member of `A` to its
position in `A'`. -/
theorem segMember_move (p : Fin (∑ i, (k i + 1))) :
    segMember n hA' ((arrPerm n hA' * (arrPerm n hA)⁻¹) p) = segMember n hA p := by
  rw [Equiv.Perm.mul_apply, segMember_spec]
  set u := arrPosition n hA (Fin.cast (flatten_arrShape_length n hA).symm p) with hu
  obtain ⟨q', hq'⟩ := (arrPosition n hA').surjective u
  rw [← hq', arrPerm_apply_arrPosition]
  unfold segMember arrMember
  rw [← hu]
  congr 2
  all_goals rw [← hq']; rfl

/-- The parameter at a position of the datum `y_A (w₁ λ(t))` is that of the member of `A` there. -/
theorem arrY_parameter (w₁ : Equiv.Perm (Fin (segmentShape n k).length)) (t : Fin m → ℂ)
    (p : Fin (∑ i, (k i + 1))) :
    permutedParameter (arrY n hA w₁)
        (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)) p =
      (((k (segMember n hA p).1 : ℝ) / 2 - ((segMember n hA p).2 : ℝ) : ℝ) : ℂ) +
        t (segMember n hA p).1 := by
  have h : w₁⁻¹ ((arrY n hA w₁)⁻¹ p) = (arrPerm n hA)⁻¹ p := by
    have h2 : ((show Equiv.Perm (Fin (segmentShape n k).length) from arrY n hA w₁) * w₁)⁻¹ p =
        (show Equiv.Perm (Fin (segmentShape n k).length) from arrPerm n hA)⁻¹ p := by
      rw [arrY_mul n hA w₁]
    exact h2
  change segmentParameter k t (w₁⁻¹ ((arrY n hA w₁)⁻¹ p)) = _
  rw [h, segMember_spec]
  unfold segmentParameter segMember arrMember
  rw [Equiv.symm_apply_apply]

end Members

section MergeHolomorphy

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)

local notation "𝕋" => F.canonicalTopologicalData

/-- For a merge `A → A'` (the member `(i, lo)` moved past a block `M` of later members of
segment `i`), the member permutation on `y_A (w₁ δ)` has a restricted presentation along the
segment parameters `t ∈ ℂ^m`: its inversions are the pairs `((i, lo), (i, j))`, `j > lo`, with gaps `j - lo > 0`. -/
theorem exists_merge_YS (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (π : letI := (𝕋).topology;
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (w₁ : Equiv.Perm (Fin (segmentShape n k).length))
    {A A' : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) (hA' : IsArrangement k A')
    {Lt M Rt : List (Fin m × ℕ)} {i : Fin m} {lo : ℕ}
    (hl : tgtList A = Lt ++ (i, lo) :: (M ++ Rt)) (hl' : tgtList A' = Lt ++ M ++ (i, lo) :: Rt)
    (hM : ∀ x ∈ M, x.1 = i ∧ lo < x.2) (t₀ : Fin m → ℂ) :
    ∃ YS : RationalFamily (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π)))
        (permutedBlocks (swapTau n k w₁ hA hA')
          (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π))))
        (fun t => permutedParameter (arrY n hA w₁)
          (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)))
        (fun t => permutedParameter (swapTau n k w₁ hA hA') (permutedParameter (arrY n hA w₁)
          (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)))),
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (swapTau n k w₁ hA hA')
          (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π))))
        (fun t => permutedParameter (arrY n hA w₁)
          (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t))) YS := by
  have h := exists_restricted_of_neg_one_lt.{uF, uV} ψ ν hcoc htemp
    (permutedBlocks (arrY n hA w₁) (permutedBlocks w₁ (segmentBlocks 𝕋 k π))) (fun _ => hπ _)
    (swapTau n k w₁ hA hA')
    (fun t => permutedParameter (arrY n hA w₁)
      (permutedParameter (B := segmentShape n k) w₁ (segmentParameter k t)))
    (fun q => segLineConst n k w₁ ((arrY n hA w₁)⁻¹ q))
    (fun q => segLineCoeff n k w₁ ((arrY n hA w₁)⁻¹ q))
    (fun t => funext fun q => congrFun (segLine_affine n k w₁ t) _) t₀ (fun ij hij => by
      rw [mem_permutationInversions_iff] at hij
      have hinv := merge_inversion_ofFn (segMember n hA) (segMember n hA')
        ((ofFn_segMember n hA).trans hl) ((ofFn_segMember n hA').trans hl')
        (nodup_ofFn_segMember n hA')
        (⇑(arrPerm n hA' * (arrPerm n hA)⁻¹ : Equiv.Perm (Fin (∑ i, (k i + 1)))))
        (segMember_move n hA hA') hij.1 hij.2
      obtain ⟨hi2, hlo⟩ := hM _ hinv.2
      obtain ⟨j, hj⟩ : ∃ j, segMember n hA ij.2 = (i, j) := ⟨_, Prod.ext hi2 rfl⟩
      rw [hj] at hlo
      dsimp only at hlo
      have hlo' : (lo : ℝ) < j := by exact_mod_cast hlo
      have e1 := arrY_parameter n hA w₁ t₀ ij.1
      have e2 := arrY_parameter n hA w₁ t₀ ij.2
      rw [e1, e2, hinv.1, hj]
      simp only [add_sub_add_right_eq_sub, Complex.sub_re, Complex.ofReal_re]
      linarith)
  obtain ⟨YS, hYS, -⟩ := h
  exact ⟨YS, hYS⟩

end MergeHolomorphy


end Langlands.NormalizedIntertwining
