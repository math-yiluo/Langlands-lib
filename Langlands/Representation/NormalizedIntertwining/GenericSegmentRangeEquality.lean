import Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeTransport
import Langlands.Representation.NormalizedIntertwining.RefinedPermutationTransport
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPointProof
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

/-!
# Equality of the images of `A₂` and `A₃` (MW §I.11, p. 642)
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

set_option maxHeartbeats 4000000 in
/-- MW §I.11, p. 642, the equality `Im A₂ = Im A₃` from the refined lists. Let `π_i` be
presented as `δ_{i,1}[v_{i,1}] × ⋯`, `Z` the flattened list of the `δ_{i,l}` with parameter
`z` refining `s`, and `τ_σ` the permutation of `Z` induced by a permutation `σ` of the blocks.
Suppose all `N(ρ, Z, z)` are holomorphic, `y₁ = α τ_{w'}` and `τ_{ww'} τ_{w'}⁻¹ = γβα` with the
holomorphy and image conditions of `normalized_rangeEquiv_of_chain`. Then the images of
`A₂ = N(w, w'π, w's)` and `A₃ = N(ww', π, s)` are equal. -/
theorem refined_range_eq (hcoc : NormalizedCocycleStatement.{uF, uV})
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (S : BlockRefinement B) (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible)
    (hiso : ∀ i,
      Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
    (w' w : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (α β γ y₁ : Equiv.Perm (Fin (B.flatten S).length))
    (hy₁ : y₁ = α * refinedPermutation B S w')
    (hγβα : refinedPermutation B S (w * w') * (refinedPermutation B S w')⁻¹ = γ * β * α)
    (hfine : ∀ ρ, IsNormalizedHolomorphicAt F ψ ν ρ
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (refinedParameter B S v s))
    (hα : IsNormalizedHolomorphicAt F ψ ν
      (B := permutedShape (B.flatten S) (refinedPermutation B S w')) α
      (permutedBlocks (refinedPermutation B S w')
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      (permutedParameter (refinedPermutation B S w') (refinedParameter B S v s)))
    (hγβ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (B.flatten S) y₁) (γ * β)
      (permutedBlocks y₁ (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      (permutedParameter y₁ (refinedParameter B S v s)))
    (hβ : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (B.flatten S) y₁) β
      (permutedBlocks y₁ (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      (permutedParameter y₁ (refinedParameter B S v s)))
    (hγ : IsNormalizedHolomorphicAt F ψ ν
      (B := permutedShape (permutedShape (B.flatten S) y₁) β) γ
      (permutedBlocks (B := permutedShape (B.flatten S) y₁) β
        (permutedBlocks y₁ (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)))
      (permutedParameter (B := permutedShape (B.flatten S) y₁) β
        (permutedParameter y₁ (refinedParameter B S v s))))
    (hσ₂ : IsNormalizedHolomorphicAt F ψ ν
      (B := permutedShape (B.flatten S) (refinedPermutation B S w'))
      (refinedPermutation B S (w * w') * (refinedPermutation B S w')⁻¹)
      (permutedBlocks (refinedPermutation B S w')
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      (permutedParameter (refinedPermutation B S w') (refinedParameter B S v s)))
    (hSI : ChainRangeLe ψ ν (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (refinedParameter B S v s) y₁ β)
    (A₂ : InducedMap F.canonicalTopologicalData (permutedShape B w') (permutedBlocks w' π)
      (permutedParameter w' s) (permutedBlocks (w * w') π) (permutedParameter (w * w') s))
    (A₃ : InducedMap F.canonicalTopologicalData B π s (permutedBlocks (w * w') π)
      (permutedParameter (w * w') s))
    (hA₂ : IsNormalizedValue F ψ ν (B := permutedShape B w') w (permutedBlocks w' π)
      (permutedParameter w' s) A₂)
    (hA₃ : IsNormalizedValue F ψ ν (w * w') π s A₃) :
    letI := F.canonicalTopologicalData.topology
    A₂.range = A₃.range := by
  let T := F.canonicalTopologicalData
  let _ := T.topology
  have hR := refinedIntertwiningAtPoint.{uF, uV}
  unfold RefinedIntertwiningAtPointStatement at hR
  -- `A₃ = A₂ ∘ A₁`.
  have hX₁ := hR p F ψ ν N B π S δ v hπ hδ hiso w' s (hfine _)
  obtain ⟨A₁, hA₁⟩ := hX₁.1.exists_value
  have hcomp : A₃ = A₂.comp A₁ := normalizedValue_comp hcoc hπ hA₁ hA₂ hA₃
  have hle : A₃.range ≤ A₂.range := by
    intro x hx
    rw [hcomp] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨A₁ f, rfl⟩
  -- `A₃` against `N(τ_{ww'}, Z, z)`.
  obtain ⟨Y₃, hY₃⟩ := (hfine (refinedPermutation B S (w * w'))).exists_value
  have hX₃ := hR p F ψ ν N B π S δ v hπ hδ hiso (w * w') s (hfine _)
  obtain ⟨src₃, tgt₃, h₃⟩ := hX₃.2 A₃ Y₃ hA₃ hY₃
  -- `A₂` against `N(τ_{ww'} τ_{w'}⁻¹, τ_{w'} Z, τ_{w'} z)`.
  obtain ⟨Φ, Ψ, hiff, htr⟩ := normalized_transport ψ ν (permutedShape_flatten B S w')
    (permutedFlatten_family_heq B S w' T δ) (permutedFlatten_parameter_heq B S w' v s)
    (refinedPermutation_permuted_heq B S w' w)
  obtain ⟨Y₂, hY₂⟩ := hσ₂.exists_value
  have hfine₂ := hiff.mpr hσ₂
  obtain ⟨F₂, hF₂⟩ := hfine₂.exists_value
  have hX₂ := hR p F ψ ν N (permutedShape B w') (permutedBlocks w' π) (permutedRefinement B S w')
    (fun i => δ (w'⁻¹ i)) (fun i => v (w'⁻¹ i)) (fun i => hπ (w'⁻¹ i))
    (fun i j => hδ (w'⁻¹ i) j) (fun i => hiso (w'⁻¹ i)) w (permutedParameter w' s) hfine₂
  obtain ⟨src₂, tgt₂, h₂⟩ := hX₂.2 A₂ F₂ hA₂ hF₂
  have h₂₃ := htr F₂ Y₂ hF₂ hY₂
  -- The chain on the refined list.
  obtain ⟨dstc, hdstc⟩ := normalized_rangeEquiv_of_chain ψ ν hcoc
    (Parabolic.flattenedSmoothFamily F T B S δ) (fun a => hδ _ _) (refinedParameter B S v s)
    (refinedPermutation B S w') α β γ y₁
    (refinedPermutation B S (w * w') * (refinedPermutation B S w')⁻¹)
    (refinedPermutation B S (w * w')) hy₁ hγβα (inv_mul_cancel_right _ _).symm hα hγβ hβ hγ
    (hfine _) hSI Y₂ Y₃ hY₂ hY₃
  -- An equivalence carrying the image of `A₂` into the image of `A₃`.
  let dst := tgt₂.trans (Ψ.trans (dstc.trans tgt₃.symm))
  have hdst : ∀ x, ∃ y, A₃ y = dst (A₂ x) := by
    intro x
    obtain ⟨g, hg⟩ := hdstc (Φ (src₂ x))
    refine ⟨src₃.symm g, EquivLike.injective tgt₃ ?_⟩
    rw [← h₃, Representation.Equiv.apply_symm_apply, hg, h₂₃ (src₂ x), h₂ x]
    exact (tgt₃.apply_symm_apply (dstc (Ψ (tgt₂ (A₂ x))))).symm
  obtain ⟨j, hj⟩ := exists_injective_rangeMap_of_commuting A₂ A₃ dst.toIntertwiningMap
    (EquivLike.injective dst) hdst
  exact (Subrepresentation.eq_of_le_of_injective_of_isAdmissible
    (induced_isAdmissible T (π := permutedBlocks (w * w') π) (fun i => (hπ _).2) _) hle j hj).symm

set_option maxHeartbeats 8000000 in
/-- MW §I.11, p. 642: `Im A₂ = Im A₃` for the segment list. Let `π'` be the list
`w'⁻¹(π_1, …, π_1, …, π_m, …, π_m)` of `k_i + 1` copies of each `π_i`, with parameter
`λ' = w'⁻¹λ(t)`, and let `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯` with square-integrable `δ_{i,l}` and
`|v_{i,l}| < 1/2`, `ε ≤ 1 - 2|v_{i,l}|`. Under conditions (a) and (c) of §I.11, the full normalized
operators `A₂ = N(w, w'π', w'λ')` and `A₃ = N(ww', π', λ')` have the same image. -/
theorem segment_range_eq (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (t : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -ε < (t i - t j).re)
    (A₂ : InducedMap F.canonicalTopologicalData
      (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))))
    (A₃ : InducedMap F.canonicalTopologicalData (permutedShape (segmentShape n k) w'⁻¹)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))))
    (hA₂ : IsNormalizedValue F ψ ν (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (segmentShapeReversal n k)
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) A₂)
    (hA₃ : IsNormalizedValue F ψ ν (B := permutedShape (segmentShape n k) w'⁻¹)
      (segmentShapeReversal n k * w')
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) A₃) :
    letI := F.canonicalTopologicalData.topology
    A₂.range = A₃.range := by
  let T := F.canonicalTopologicalData
  let S := permutedSegmentRefinement n k len n' hsum w'
  let e := (permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv S
  let δ' : ∀ j, Blocks.{uF, max uF uV} T (S j) := fun j l =>
    δ ((segmentShapePosition n k).symm (w' j)).1 l
  let v' : ∀ j, Fin (S j).length → ℝ := fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l
  let Z := Parabolic.flattenedSmoothFamily F T (permutedShape (segmentShape n k) w'⁻¹) S δ'
  have hZ (a : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten S).length) :
      letI := T.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧ T.IsSquareIntegrable (Z a).representation :=
    let i := ((segmentShapePosition n k).symm (w' (e.symm a).1)).1
    ⟨(hδ i (e.symm a).2).1, (hδ i (e.symm a).2).2.2.isAdmissible, (hδ i (e.symm a).2).2.1,
      (hδ i (e.symm a).2).2.2⟩
  have hv₀ : ∀ i l, |v i l| < 1 / 2 := fun i l => (hv i l).1
  exact refined_range_eq ψ ν hcoc
    (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks T k π))
    (fun j => hπ _) S δ' v'
    (fun j l => let i := ((segmentShapePosition n k).symm (w' j)).1
      ⟨(hδ i l).1, (hδ i l).2.2.isAdmissible⟩)
    (fun j => hiso _) w' (segmentShapeReversal n k)
    (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
    (flatSegmentRegrouping n k len n' hsum w') (flatSegmentReversal n k len n' hsum w')
    (flatSegmentUngrouping n k len n' hsum w') (flatSegmentArrangement n k len n' hsum w')
    (inv_mul_cancel_right _ _).symm
    (by simp only [S, flatSegmentUngrouping, flatSegmentRegrouping]; group; rfl)
    (refinedParameter_normalizedHolomorphic hcoc htemp ψ ν S Z hZ v' ε (fun j l => hv _ l) _ ha)
    (flatSegmentRegrouping_holomorphic n k len n' hsum w' hcoc htemp ψ ν Z hZ v hv₀ t)
    (flatSegmentUngrouping_reversal_holomorphic n k len n' hsum w' hcoc htemp ψ ν Z hZ v hv₀ t)
    (flatSegmentReversal_holomorphic n k len n' hsum w' hcoc htemp ψ ν Z hZ v hv₀ t)
    (flatSegmentUngrouping_holomorphic n k len n' hsum w' hcoc htemp ψ ν Z hZ v hv₀ t)
    (flatSegmentMove_reversal_holomorphic n k len n' hsum w' hcoc htemp ψ ν Z hZ v hv₀ t)
    (flatSegment_chainRangeLe n k len n' hsum w' ψ ν hcoc htemp hD δ hδ v ε hv t ha hc)
    A₂ A₃ hA₂ hA₃

set_option maxHeartbeats 4000000 in
/-- MW §I.11, p. 642: holomorphy of `A₂ = N(w, w'π, w's)` from the refined list. If
`N(τ_{ww'} τ_{w'}⁻¹, τ_{w'}Z, τ_{w'}z)` is holomorphic, then so is `N(w, w'π, w's)`: the first
operator is the refined operator of the second for the moved refinement. -/
theorem refined_moved_holomorphic
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (S : BlockRefinement B) (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible)
    (hiso : ∀ i,
      Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
    (w' w : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hσ₂ : IsNormalizedHolomorphicAt F ψ ν
      (B := permutedShape (B.flatten S) (refinedPermutation B S w'))
      (refinedPermutation B S (w * w') * (refinedPermutation B S w')⁻¹)
      (permutedBlocks (refinedPermutation B S w')
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      (permutedParameter (refinedPermutation B S w') (refinedParameter B S v s))) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B w') w (permutedBlocks w' π)
      (permutedParameter w' s) := by
  let T := F.canonicalTopologicalData
  have hR := refinedIntertwiningAtPoint.{uF, uV}
  unfold RefinedIntertwiningAtPointStatement at hR
  obtain ⟨Φ, Ψ, hiff, htr⟩ := normalized_transport ψ ν (permutedShape_flatten B S w')
    (permutedFlatten_family_heq B S w' T δ) (permutedFlatten_parameter_heq B S w' v s)
    (refinedPermutation_permuted_heq B S w' w)
  exact (hR p F ψ ν N (permutedShape B w') (permutedBlocks w' π) (permutedRefinement B S w')
    (fun i => δ (w'⁻¹ i)) (fun i => v (w'⁻¹ i)) (fun i => hπ (w'⁻¹ i))
    (fun i j => hδ (w'⁻¹ i) j) (fun i => hiso (w'⁻¹ i)) w (permutedParameter w' s)
    (hiff.mpr hσ₂)).1

set_option maxHeartbeats 8000000 in
/-- For the segment list of MW §I.11, p. 642, `A₂ = N(w, w'π', w'λ')` is holomorphic at every
`t`. Each inversion in the move from `(i, c, l)` to `(i, k_i - c, l)` has the same original
segment index `i` and copy indices `c < c'`. The inner indices `l` and `l'` can differ.
The real parameter difference `c' - c + v_{i,l} - v_{i,l'}` is positive under the half-unit
bounds. -/
theorem segment_moved_holomorphic (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (t : Fin m → ℂ) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (segmentShapeReversal n k)
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) := by
  let T := F.canonicalTopologicalData
  let S := permutedSegmentRefinement n k len n' hsum w'
  let e := (permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv S
  let δ' : ∀ j, Blocks.{uF, max uF uV} T (S j) := fun j l =>
    δ ((segmentShapePosition n k).symm (w' j)).1 l
  let v' : ∀ j, Fin (S j).length → ℝ := fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l
  let Z := Parabolic.flattenedSmoothFamily F T (permutedShape (segmentShape n k) w'⁻¹) S δ'
  have hZ (a : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten S).length) :
      letI := T.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧ T.IsSquareIntegrable (Z a).representation :=
    let i := ((segmentShapePosition n k).symm (w' (e.symm a).1)).1
    ⟨(hδ i (e.symm a).2).1, (hδ i (e.symm a).2).2.2.isAdmissible, (hδ i (e.symm a).2).2.1,
      (hδ i (e.symm a).2).2.2⟩
  exact refined_moved_holomorphic ψ ν
    (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks T k π))
    (fun j => hπ _) S δ' v'
    (fun j l => let i := ((segmentShapePosition n k).symm (w' j)).1
      ⟨(hδ i l).1, (hδ i l).2.2.isAdmissible⟩)
    (fun j => hiso _) w' (segmentShapeReversal n k)
    (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
    (flatSegmentMove_reversal_holomorphic n k len n' hsum w' hcoc htemp ψ ν Z hZ v hv t)

set_option maxHeartbeats 1000000 in
/-- A value of the restriction of `N(σ, π, ·)` along an affine map `θ₀` with integral linear
part is a value of `N(σ, π, θ₀ s)` whenever the latter is holomorphic. -/
theorem isNormalizedValue_of_restricted
    {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {ι : Type} [Fintype ι] (θ₀ : (ι → ℂ) → Fin B.length → ℂ) (c : Fin B.length → ℂ)
    (n : Fin B.length → ι → ℤ) (hθ₀ : ∀ t, θ₀ t = fun i => c i + ∑ k, (n i k : ℂ) * t k)
    {s : ι → ℂ} (hhol : IsNormalizedHolomorphicAt F ψ ν σ π (θ₀ s))
    {A : InducedMap F.canonicalTopologicalData B π (θ₀ s) (permutedBlocks σ π)
      (permutedParameter σ (θ₀ s))}
    (hA : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ π) θ₀) s A) :
    IsNormalizedValue F ψ ν σ π (θ₀ s) A := by
  obtain ⟨P, hP, hreg⟩ := hhol
  have hv := isValueAt_restricted_of_isRegularAt hP θ₀ c n hθ₀ hreg
  rw [restrictedNormalizedValue_unique ψ ν hA hv]
  exact ⟨P, hP, hreg, rfl⟩

set_option maxHeartbeats 2000000 in
/-- MW §I.11, p. 642: under condition (a) of §I.11 at `t`, every `N(σ, π', λ'(t))` on the segment
list is holomorphic with nonzero values, by the refinement into square-integrable factors. -/
theorem segment_holomorphic_ne_zero (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (t : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₂).re)
    (σ : Equiv.Perm (Fin (segmentShape n k).length)) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (segmentShape n k) w'⁻¹) σ
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) ∧
      ∀ A, IsNormalizedValue F ψ ν (B := permutedShape (segmentShape n k) w'⁻¹) σ
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) A → A ≠ 0 := by
  let T := F.canonicalTopologicalData
  let R := permutedSegmentRefinement n k len n' hsum w'
  let δ' : ∀ j, Blocks.{uF, max uF uV} T (R j) := fun j l =>
    δ ((segmentShapePosition n k).symm (w' j)).1 l
  let v' : ∀ j, Fin (R j).length → ℝ := fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l
  exact squareIntegrableRefinement_holomorphic_ne_zero refinedIntertwiningAtPoint
    hcoc htemp ψ ν (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks T k π))
    (fun j => hπ _) R δ' v'
    (fun j l => hδ ((segmentShapePosition n k).symm (w' j)).1 l) (fun j => hiso _) σ
    (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
    (refinedParameter_neg_one_lt R v' ε (fun j l => hv ((segmentShapePosition n k).symm (w' j)).1 l)
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) ha)

set_option maxHeartbeats 2000000 in
/-- Under condition (a) of §I.11 at `t`, a value at `t` of the restriction of `N(σ, π', ·)` along
`λ'` is a value of `N(σ, π', λ'(t))`. -/
theorem segment_restricted_isNormalizedValue (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (t : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₂).re)
    (σ : Equiv.Perm (Fin (segmentShape n k).length))
    {A : InducedMap F.canonicalTopologicalData (permutedShape (segmentShape n k) w'⁻¹)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) σ
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) σ
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))}
    (hA : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      (B := permutedShape (segmentShape n k) w'⁻¹) σ
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) t A) :
    IsNormalizedValue F ψ ν (B := permutedShape (segmentShape n k) w'⁻¹) σ
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) A :=
  isNormalizedValue_of_restricted ψ ν
    (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
    (fun j => segmentParameter k 0 ((w'⁻¹)⁻¹ j))
    (fun j i => if i = ((segmentPosition k).symm ((w'⁻¹)⁻¹ j)).1 then 1 else 0)
    (segmentParameter_reindex_affine k fun j => (w'⁻¹)⁻¹ j)
    (segment_holomorphic_ne_zero ψ ν hcoc htemp n k len n' hsum w' π hπ δ hδ v ε hv hiso t ha σ).1
    hA

set_option maxHeartbeats 2000000 in
/-- A value at `t` of the restriction of `N(w, w'π', ·)` along `w'λ'` is a value of
`N(w, w'π', w'λ'(t))`. -/
theorem segment_moved_restricted_isNormalizedValue (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (t : Fin m → ℂ)
    {A : InducedMap F.canonicalTopologicalData
      (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
      (permutedBlocks (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
        (segmentShapeReversal n k)
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))))
      (permutedParameter (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
        (segmentShapeReversal n k)
        (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))))}
    (hA : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') (segmentShapeReversal n k)
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))))
      (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))) t A) :
    IsNormalizedValue F ψ ν (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (segmentShapeReversal n k)
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) A :=
  isNormalizedValue_of_restricted ψ ν
    (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
    (fun j => segmentParameter k 0 ((w'⁻¹)⁻¹ (w'⁻¹ j)))
    (fun j i => if i = ((segmentPosition k).symm ((w'⁻¹)⁻¹ (w'⁻¹ j))).1 then 1 else 0)
    (segmentParameter_reindex_affine k fun j => (w'⁻¹)⁻¹ (w'⁻¹ j))
    (segment_moved_holomorphic ψ ν hcoc htemp n k len n' hsum w' π hπ δ hδ v hv hiso t) hA

set_option maxHeartbeats 4000000 in
/-- MW §I.11, p. 642, `Im A₂ = Im A₃` for the restricted families: under conditions (a) and (c)
of §I.11 at `t`, every value at `t` of the restriction of `N(w, w'π', ·)` along `w'λ'` and every
value at `t` of the restriction of `N(ww', π', ·)` along `λ'` have the same image. -/
theorem segment_restricted_range_eq (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (t : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -ε < (t i - t j).re)
    (A₂ : InducedMap F.canonicalTopologicalData
      (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))))
    (A₃ : InducedMap F.canonicalTopologicalData (permutedShape (segmentShape n k) w'⁻¹)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))))
    (hA₂ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') (segmentShapeReversal n k)
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹
            (segmentBlocks F.canonicalTopologicalData k π))))
        (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) :
      RationalFamily
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹
            (segmentBlocks F.canonicalTopologicalData k π)))
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹)
          (segmentShapeReversal n k * w')
          (permutedBlocks (B := segmentShape n k) w'⁻¹
            (segmentBlocks F.canonicalTopologicalData k π)))
        (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
        (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹)
          (segmentShapeReversal n k * w')
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) → Prop) t A₂)
    (hA₃ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹
          (segmentBlocks F.canonicalTopologicalData k π)))
        (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) t A₃) :
    letI := F.canonicalTopologicalData.topology
    A₂.range = A₃.range :=
  segment_range_eq ψ ν hcoc htemp hD n k len n' hsum w' π hπ δ hδ v ε hv hiso t ha hc A₂ A₃
    (segment_moved_restricted_isNormalizedValue ψ ν hcoc htemp n k len n' hsum w' π hπ δ hδ v
      (fun i l => (hv i l).1) hiso t hA₂)
    (segment_restricted_isNormalizedValue ψ ν hcoc htemp n k len n' hsum w' π hπ δ hδ v ε hv hiso
      t ha (segmentShapeReversal n k * w') hA₃)

end Langlands.NormalizedIntertwining
