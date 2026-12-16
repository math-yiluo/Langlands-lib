import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorParameters

/-! # Refining both endpoint cuts of a real segment -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open private surjection_of_heq from Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairQuotientReduction
open private topFusionLengths topFusionRank topFusionBlocks_isSegmentQuotient flattenTopFusion_position from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopFusion
open private bottomFusionLengths bottomFusionRank bottomFusionBlocks_isSegmentQuotient bottomFusionPosition from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentBottomFusion
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem refineCut (δ : Block ℝ 2) (hδ : δ.IsIrreducibleAdmissible)
    (k : ℕ) (l : Fin 2 → ℕ) (hlen : ∑ i, (l i + 1) = k + 1)
    (hr : (k + 1) * 2 = ∑ i, (l i + 1) * 2)
    (J : Blocks ℝ (segmentBlockShape (fun _ => 1) l)) (s : Fin 2 → ℂ)
    (hJ : ∀ i, IsSegmentQuotient (J i) δ (l i) (by decide) rfl (-(l i : ℝ)/2))
    (hs : ∀ i j, s i + descendingShift (l i) j =
      descendingShift k (finCongr hlen (segmentPosition l ⟨i,j⟩))) :
    let C := repeatedShape k 2 (by decide) hr
    let ρ : Blocks ℝ C := fun _ => δ
    ∃ Q : InducedMap ρ (descendingShift k) J s, Function.Surjective Q.1 := by
  let B := segmentBlockShape (fun _ => 1) l
  let R := segmentRefinement (fun _ => 1) l
  let π (i : Fin 2) : Blocks ℝ (R i) := fun _ => δ
  let v (i : Fin 2) := descendingShift (l i)
  have hinner (i : Fin 2) : ∃ q : HarishChandraPair.coefficientIntertwiners
      (inducedRep (π i) (v i)) (inducedLie (π i) (v i)) (J i).gkRep (J i).gkLie,
      Function.Surjective q.1 := by
    obtain ⟨q, hq, hsurj⟩ := (hJ i).2
    exact ⟨⟨q, hq⟩, hsurj⟩
  have hflat := refinementSurjections.1.1 _ B R π v J s (fun _ _ => hδ.2) hinner
  let C := repeatedShape k 2 (by decide) hr
  let ρ : Blocks ℝ C := fun _ => δ
  let e := B.flattenBlockEquiv R
  let e' := e.trans (finCongr (show (B.flatten R).length = C.length from hlen))
  have ha := inducingData_heq_of_labels (F := ℝ)
    (π := flattenedBlocks (B := B) (S := R) π) (π' := ρ)
    (s := complexRefinedParameter B R v s) (s' := descendingShift k)
    e e' (fun _ => rfl) (B.flatten_size_flattenBlockEquiv R) ?_ ?_
  · exact surjection_of_heq (eq_of_heq ha.2.1) ha.2.2.1 ha.2.2.2 hflat
  · rintro ⟨i,j⟩
    exact HEq.rfl
  · rintro ⟨i,j⟩
    change s (e.symm (e ⟨i,j⟩)).1 + v (e.symm (e ⟨i,j⟩)).1 (e.symm (e ⟨i,j⟩)).2 =
      descendingShift k (e' ⟨i,j⟩)
    rw [Equiv.symm_apply_apply]
    exact hs i j

/-- The fine descending induction maps onto each partial induction, using
one centered shorter quotient for both endpoint cuts. -/
def RealDualExteriorRefinement : Prop :=
  ∀ (k : ℕ) (δ : Block ℝ 2) (I : Block ℝ ((k+1)*2)), δ.IsIrreducibleAdmissible →
    IsSegmentQuotient I δ k (by decide) rfl (-(k : ℝ)/2) →
    let A := repeatedShape (k+1) 2 (by decide) (topFusionRank 1 k)
    let B := repeatedShape (k+1) 2 (by decide) (bottomFusionRank 1 k)
    let π : Blocks ℝ A := fun _ => δ
    let ρ : Blocks ℝ B := fun _ => δ
    (∃ Q : InducedMap π (descendingShift (k+1)) (segmentTopFusionBlocks δ I)
      (segmentTopFusionParameter k), Function.Surjective Q.1) ∧
    (∃ Q : InducedMap ρ (descendingShift (k+1)) (segmentBottomFusionBlocks I δ)
      (segmentBottomFusionParameter k), Function.Surjective Q.1)

#check RealDualExteriorRefinement

theorem realDualExteriorRefinement : RealDualExteriorRefinement := by
  intro k δ I hδ hI
  constructor
  · refine refineCut δ hδ (k+1) (topFusionLengths k) ?_ (topFusionRank 1 k)
      _ _ (topFusionBlocks_isSegmentQuotient hδ hI) ?_
    · rw [Fin.sum_univ_two]
      change 1 + (k+1) = k+1+1
      omega
    · intro i j
      simp only [descendingShift,finCongr_apply,Fin.val_cast,flattenTopFusion_position,Nat.cast_add]
      fin_cases i <;> simp [segmentTopFusionParameter,topFusionLengths] <;> ring
  · refine refineCut δ hδ (k+1) (bottomFusionLengths k) ?_ (bottomFusionRank 1 k)
      _ _ (bottomFusionBlocks_isSegmentQuotient hδ hI) ?_
    · rw [Fin.sum_univ_two]
      rfl
    · intro i j
      simp only [descendingShift,finCongr_apply,Fin.val_cast,bottomFusionPosition,Nat.cast_add]
      fin_cases i <;> simp [segmentBottomFusionParameter,bottomFusionLengths] <;> ring

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
