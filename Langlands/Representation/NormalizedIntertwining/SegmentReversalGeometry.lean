import Langlands.Representation.NormalizedIntertwining.SegmentDiagram
import Langlands.Representation.Parabolic.FlattenedProductInduction
import Langlands.Group.GL.AdjacentMergeShape

/-!
# Coordinates for the internal reversals of segments

The segment shape is the flattening of the uniform refinements of the
segment block shape. Reversing within these refinements keeps the coarse
blocks fixed and partitions the inversions by segment.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

variable {m : ℕ}

/-- Refine each segment block into the equal-rank copies of its original block. -/
def segmentRefinement (n k : Fin m → ℕ) : BlockRefinement (segmentBlockShape n k) :=
  fun i => BlockShape.uniform (k i + 1) (n i + 1) (Nat.succ_pos _)

theorem flatten_segmentRefinement (n k : Fin m → ℕ) :
    (segmentBlockShape n k).flatten (segmentRefinement n k) = segmentShape n k :=
  rfl

theorem segmentStageRank (n k : Fin m → ℕ) (q : Σ i, Fin (k i + 1)) :
    (segmentRefinement n k q.1).size q.2 =
      (segmentShape n k).size (segmentPosition k q) := by
  change n q.1 + 1 = n ((segmentPosition k).symm (segmentPosition k q)).1 + 1
  rw [Equiv.symm_apply_apply]

theorem segmentStageIndex (n k : Fin m → ℕ) (i : Fin m) (j : Fin (k i + 1))
    (x : Fin ((segmentRefinement n k i).size j)) :
    (segmentBlockShape n k).index i ((segmentRefinement n k i).index j x) =
      (segmentShape n k).index (segmentPosition k ⟨i, j⟩)
        (Fin.cast (segmentStageRank n k ⟨i, j⟩) x) :=
  (segmentBlockShape n k).index_index_eq_flatten (segmentRefinement n k) ⟨i, j⟩ x

@[simp]
theorem segmentReversal_position (k : Fin m → ℕ) (i : Fin m) (a : Fin (k i + 1)) :
    segmentReversal k (segmentPosition k ⟨i, a⟩) = segmentPosition k ⟨i, a.rev⟩ := by
  simp [segmentReversal]

@[simp]
theorem segmentReversal_symm (k : Fin m → ℕ) : (segmentReversal k).symm = segmentReversal k := by
  apply Equiv.ext
  intro j
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
  apply (segmentReversal k).injective
  rw [Equiv.apply_symm_apply, segmentReversal_position, segmentReversal_position, Fin.rev_rev]

/-- A reversal is invisible to the list of ranks of the fine blocks. -/
theorem permutedShape_segmentReversal (n k : Fin m → ℕ) :
    permutedShape (segmentShape n k) (segmentReversal k) = segmentShape n k := by
  refine BlockShape.ext_of_size (B₁ := permutedShape (segmentShape n k) (segmentReversal k))
    (B₂ := segmentShape n k) rfl ?_
  intro j
  obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective j
  change n ((segmentPosition k).symm ((segmentReversal k).symm (segmentPosition k ⟨i, a⟩))).1 + 1 =
    n ((segmentPosition k).symm (segmentPosition k ⟨i, a⟩)).1 + 1
  simp

/-- A pair of occurrences is inverted exactly when it lies in one segment in increasing order. -/
theorem mem_segmentReversal_inversions_positions (k : Fin m → ℕ)
    (i j : Fin m) (a : Fin (k i + 1)) (b : Fin (k j + 1)) :
    (segmentPosition k ⟨i, a⟩, segmentPosition k ⟨j, b⟩) ∈
        permutationInversions (∑ i, (k i + 1)) (segmentReversal k) ↔
      i = j ∧ a.val < b.val := by
  rw [mem_permutationInversions_iff]
  change (_ < _ ∧ segmentReversal k (segmentPosition k ⟨j, b⟩) <
    segmentReversal k (segmentPosition k ⟨i, a⟩)) ↔ _
  rw [segmentReversal_position, segmentReversal_position]
  simp only [segmentPosition, BlockShape.finSigmaFinEquiv_lt_iff]
  constructor
  · rintro ⟨hab, hba⟩
    rcases hab with hij | hij
    · rcases hba with hji | ⟨hji, _⟩
      · exact (lt_asymm hij hji).elim
      · exact (ne_of_lt hij hji.symm).elim
    · exact hij
  · rintro ⟨rfl, hab⟩
    exact ⟨Or.inr ⟨rfl, hab⟩, Or.inr ⟨rfl, Fin.rev_lt_rev.mpr hab⟩⟩

/-- The inversion pairs of the simultaneous reversal are the disjoint union
of those from the individual segments. -/
theorem prod_segmentReversal_inversions {M : Type*} [CommMonoid M] (k : Fin m → ℕ)
    (f : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) → M) :
    ∏ q ∈ permutationInversions _ (segmentReversal k), f q =
      ∏ i, ∏ ab ∈ permutationInversions _ (Fin.revPerm : Equiv.Perm (Fin (k i + 1))),
        f (segmentPosition k ⟨i, ab.1⟩, segmentPosition k ⟨i, ab.2⟩) := by
  classical
  let embed (q : Σ i : Fin m, Fin (k i + 1) × Fin (k i + 1)) :=
    (segmentPosition k ⟨q.1, q.2.1⟩, segmentPosition k ⟨q.1, q.2.2⟩)
  symm
  refine (Finset.prod_sigma Finset.univ
    (fun i : Fin m => permutationInversions (k i + 1) Fin.revPerm) (f ∘ embed)).symm.trans ?_
  refine Finset.prod_bij (fun q _ => embed q) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, a, b⟩ h
    exact (mem_segmentReversal_inversions_positions k i i a b).mpr
      ⟨rfl, ((mem_permutationInversions_iff _ _ _).mp (Finset.mem_sigma.mp h).2).1⟩
  · rintro ⟨i, a, b⟩ _ ⟨j, c, d⟩ _ h
    have h₁ := (segmentPosition k).injective (congrArg Prod.fst h)
    have h₂ := (segmentPosition k).injective (congrArg Prod.snd h)
    have h₀ : i = j := congrArg Sigma.fst h₁
    subst j
    have hac : a = c := eq_of_heq (Sigma.mk.inj_iff.mp h₁).2
    have hbd : b = d := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    subst c
    subst d
    rfl
  · rintro ⟨u, v⟩ huv
    obtain ⟨⟨i, a⟩, rfl⟩ := (segmentPosition k).surjective u
    obtain ⟨⟨j, b⟩, rfl⟩ := (segmentPosition k).surjective v
    obtain ⟨rfl, hab⟩ := (mem_segmentReversal_inversions_positions k i j a b).mp huv
    refine ⟨⟨i, a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (mem_permutationInversions_iff _ _ _).mpr ⟨hab, Fin.rev_lt_rev.mpr hab⟩

section InversionCoordinates

variable (n k : Fin m → ℕ)

local notation "B₀" => segmentShape n k
local notation "S₀" => segmentRefinement n k

private theorem segmentReversal_invertedPair_iff
    (i j : Fin m) (a : Fin (k i + 1)) (b : Fin (k j + 1)) :
    (segmentPosition k ⟨i, a⟩ < segmentPosition k ⟨j, b⟩ ∧
      (segmentReversal k)⁻¹ (segmentPosition k ⟨j, b⟩) <
        (segmentReversal k)⁻¹ (segmentPosition k ⟨i, a⟩)) ↔ i = j ∧ a.val < b.val := by
  have hw : (segmentReversal k)⁻¹ = segmentReversal k := segmentReversal_symm k
  rw [hw]
  exact (mem_permutationInversions_iff _ (segmentReversal k)
    (segmentPosition k ⟨i, a⟩, segmentPosition k ⟨j, b⟩)).symm.trans
      (mem_segmentReversal_inversions_positions k i j a b)

private def segmentInvertedPairMap
    (i : Fin m) (q : InvertedPair (S₀ i) Fin.revPerm) :
    InvertedPair B₀ (segmentReversal k) :=
  let a := q.val.val.1
  let b := q.val.val.2
  let h := (segmentReversal_invertedPair_iff k i i a b).mpr ⟨rfl, q.val.property⟩
  ⟨⟨(segmentPosition k ⟨i, a⟩, segmentPosition k ⟨i, b⟩), h.1⟩, h.2⟩

private def segmentInvertedPairEquiv :
    (Σ i, InvertedPair (S₀ i) Fin.revPerm) ≃ InvertedPair B₀ (segmentReversal k) := by
  refine Equiv.ofBijective (fun q => segmentInvertedPairMap n k q.1 q.2) ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    let e := segmentPosition k
    have h₁ := e.injective (congrArg (fun q : InvertedPair B₀ (segmentReversal k) =>
      q.val.val.1) h)
    have h₂ := e.injective (congrArg (fun q : InvertedPair B₀ (segmentReversal k) =>
      q.val.val.2) h)
    change (⟨i, a.val.val.1⟩ : Σ l, Fin (k l + 1)) = ⟨j, b.val.val.1⟩ at h₁
    change (⟨i, a.val.val.2⟩ : Σ l, Fin (k l + 1)) = ⟨j, b.val.val.2⟩ at h₂
    have hij : i = j := congrArg Sigma.fst h₁
    subst j
    have hab := eq_of_heq (Sigma.mk.inj_iff.mp h₁).2
    have hab' := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    have hq : a = b := Subtype.ext (Subtype.ext (Prod.ext hab hab'))
    subst b
    rfl
  · intro q
    obtain ⟨⟨i, a⟩, ha⟩ := (segmentPosition k).surjective q.val.val.1
    obtain ⟨⟨j, b⟩, hb⟩ := (segmentPosition k).surjective q.val.val.2
    have h := (segmentReversal_invertedPair_iff k i j a b).mp (by
      rw [ha, hb]
      exact ⟨q.val.property, q.property⟩)
    obtain ⟨rfl, hab⟩ := h
    let q' : InvertedPair (S₀ i) Fin.revPerm :=
      ⟨⟨(a, b), hab⟩, Fin.rev_lt_rev.mpr hab⟩
    exact ⟨⟨i, q'⟩, Subtype.ext (Subtype.ext (Prod.ext ha hb))⟩

theorem segmentReversedBlockSize (i : Fin m) (a : Fin (k i + 1)) :
    (permutedShape B₀ (segmentReversal k)).size (segmentPosition k ⟨i, a⟩) = n i + 1 := by
  change n ((segmentPosition k).symm ((segmentReversal k).symm (segmentPosition k ⟨i, a⟩))).1 +
    1 = _
  simp

/-- Every scalar integration coordinate of the simultaneous reversal belongs
to the reversal inside one segment. -/
def segmentInversionCoordinatesEquiv :
    (Σ i, InversionCoordinates (S₀ i) Fin.revPerm) ≃ InversionCoordinates B₀ (segmentReversal k) :=
  (Equiv.sigmaAssoc (fun i (q : InvertedPair (S₀ i) Fin.revPerm) =>
    Fin ((permutedShape (S₀ i) Fin.revPerm).size q.val.val.1) ×
      Fin ((permutedShape (S₀ i) Fin.revPerm).size q.val.val.2))).symm.trans
    (Equiv.sigmaCongr (segmentInvertedPairEquiv n k) fun ⟨i, q⟩ =>
      (finCongr (segmentReversedBlockSize n k i q.val.val.1).symm).prodCongr
        (finCongr (segmentReversedBlockSize n k i q.val.val.2).symm))

open MeasureTheory

private theorem measurePreserving_piUncurry {I : Type*} {K : I → Type*}
    [Fintype I] [∀ i, Fintype (K i)] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => X)).symm
      (Measure.pi fun i => Measure.pi fun _ : K i => μ)
      (Measure.pi fun _ : Σ i, K i => μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => X)
  let μ₀ := Measure.pi fun i => Measure.pi fun _ : K i => μ
  refine ⟨e.symm.measurable, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  change (Measure.map e.symm μ₀) (Set.univ.pi s) = _
  rw [e.symm.map_apply (μ := μ₀) (Set.univ.pi s)]
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi fun j => s ⟨i, j⟩) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h q => h q.1 q.2⟩
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

variable {p : ℕ} [Fact p.Prime] {F : PadicField p} [MeasurableSpace F.Carrier]

/-- Read the inversion coordinate functions separately in each segment. -/
def segmentInversionCoordinateFunctions :
    (InversionCoordinates B₀ (segmentReversal k) → F.Carrier) ≃ᵐ
      (∀ i, InversionCoordinates (S₀ i) Fin.revPerm → F.Carrier) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Σ i, InversionCoordinates (S₀ i) Fin.revPerm => F.Carrier)
    (segmentInversionCoordinatesEquiv n k).symm).trans
      (MeasurableEquiv.piCurry (fun (i : Fin m) (_ : InversionCoordinates (S₀ i) Fin.revPerm) =>
        F.Carrier))

/-- The product Haar measure on fine inversion coordinates is the product of
the measures on the segment coordinates, with their original scales. -/
theorem measurePreserving_segmentInversionCoordinateFunctions
    (μ : Measure F.Carrier) [SigmaFinite μ] :
    MeasurePreserving (segmentInversionCoordinateFunctions (F := F) n k)
      (Measure.pi fun _ : InversionCoordinates B₀ (segmentReversal k) => μ)
      (Measure.pi fun i => Measure.pi fun _ : InversionCoordinates (S₀ i) Fin.revPerm => μ) :=
  (measurePreserving_piUncurry μ).symm.comp (measurePreserving_piCongrLeft
    (fun _ : Σ i, InversionCoordinates (S₀ i) Fin.revPerm => μ)
    (segmentInversionCoordinatesEquiv n k).symm)

end InversionCoordinates

end Langlands.NormalizedIntertwining
