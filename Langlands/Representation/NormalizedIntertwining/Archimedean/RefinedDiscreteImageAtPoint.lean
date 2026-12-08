import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesImageAtPoint
import Langlands.Representation.NormalizedIntertwining.Archimedean.LabelledInducingData
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRegroupingInversions

/-! # The discrete-series image after collecting refined segments -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement

open GeneralLinear Geometric

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℕ)
  {C : ∀ i, BlockShape (n i + 1)} (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ) (s : Fin m → ℂ)

local notation "P" => Equiv.Perm (Fin (∑ i, (k i + 1)))

/-- The block of a label, independent of the copy number. -/
abbrev labelBlock (z : Label k C) : Block F ((C z.1.1).size z.1.2) := δ z.1.1 z.1.2

/-- The list of blocks in flattened copy order after a coarse permutation. -/
def copyBlocks (p : P) : Blocks F (flatShape k C p) := fun j => labelBlock k δ (copyLabel k C p j)

@[simp]
theorem copyBlocks_flatten (p : P) (j : Fin (∑ i, (k i + 1)))
    (l : Fin ((refinement k C p) j).length) :
    HEq (copyBlocks k δ p
      ((permutedShape (segmentShape n k) p).flattenBlockEquiv (refinement k C p) ⟨j, l⟩))
      (δ ((segmentPosition k).symm (p⁻¹ j)).1 l) := by
  exact congr_arg_heq (labelBlock k δ) (copyLabel_flatten k C p j l)

private theorem groupedRank_succ (j : Fin (∑ i, (C i).length)) :
    groupedRank C j + 1 = (C ((factorPosition C).symm j).1).size ((factorPosition C).symm j).2 :=
  Nat.sub_add_cancel ((C _).positive _)

/-- The discrete-series block at the start of each of the grouped segments. -/
def groupedBlocks (j : Fin (∑ i, (C i).length)) : Block F (groupedRank C j + 1) :=
  cast (congrArg (Block F) (groupedRank_succ j).symm)
    (δ ((factorPosition C).symm j).1 ((factorPosition C).symm j).2)

private theorem groupedBlock_heq (j : Fin (∑ i, (C i).length)) :
    HEq (groupedBlocks δ j) (δ ((factorPosition C).symm j).1 ((factorPosition C).symm j).2) :=
  cast_heq _ _

private theorem groupedBlock_factorPosition_heq (x : Factor C) :
    HEq (groupedBlocks δ (factorPosition C x)) (δ x.1 x.2) :=
  (groupedBlock_heq δ _).trans
    (congr_arg_heq (fun a : Factor C => δ a.1 a.2) ((factorPosition C).symm_apply_apply x))

private theorem groupedBlock_position_heq (x : Label k C) :
    HEq (segmentBlocks (groupedCopies k C) (groupedBlocks δ) (groupedPosition k C x))
      (labelBlock k δ x) := by
  have h : (segmentPosition (groupedCopies k C)).symm (groupedPosition k C x) =
      groupedPair k C x := (segmentPosition (groupedCopies k C)).symm_apply_apply _
  have hp := (congrArg (fun z : Σ j, Fin (groupedCopies k C j + 1) => z.1) h).trans
    (groupedPair_fst k C x)
  exact (congr_arg_heq (groupedBlocks δ) hp).trans (groupedBlock_factorPosition_heq δ x.1)

section Image

variable [MeasurableSpace F] {S : ParameterSystem F}

private theorem block_discrete_of_heq {d e : ℕ} {u : Block F d} {b : Block F e}
    (h : d = e) (hu : HEq u b)
    (hb : b.IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S b x) :
    u.IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S u x := by
  subst e
  rw [eq_of_heq hu]
  exact hb

private theorem grouped_image_transport {a : Fˣ} {N N' : ℕ} {B : BlockShape N} {B' : BlockShape N'}
    {D : Blocks F B} {D' : Blocks F B'} {t : Fin B.length → ℂ} {t' : Fin B'.length → ℂ}
    {ν R : Equiv.Perm (Fin B.length)} {ν' R' : Equiv.Perm (Fin B'.length)}
    (hN : N = N') (hB : HEq B B') (hD : HEq D D') (ht : HEq t t') (hν : HEq ν ν') (hR : HEq R R')
    (h : (∀ i j : Fin B'.length, i < j → -1 < (t' i - t' j).re) →
      ∀ A₂ A₃, IsNormalizedValue S a (B := permutedShape B' ν') R' (permutedBlocks ν' D') (permutedParameter ν' t') A₂ →
        IsNormalizedValue S a (R' * ν') D' t' A₃ → LinearMap.range A₂.1 ≤ LinearMap.range A₃.1) :
    (∀ i j : Fin B.length, i < j → -1 < (t i - t j).re) →
      ∀ A₂ A₃, IsNormalizedValue S a (B := permutedShape B ν) R (permutedBlocks ν D) (permutedParameter ν t) A₂ →
        IsNormalizedValue S a (R * ν) D t A₃ → LinearMap.range A₂.1 ≤ LinearMap.range A₃.1 := by
  subst N'
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hν
  obtain rfl := eq_of_heq hR
  exact h

set_option maxHeartbeats 12000000 in
/-- With both real-part bounds, the image of the discrete-series reversal in grouped order
is contained in the image of the operator from the refined permuted source to that order. -/
theorem regrouped_image_le (hD : DiscreteSeriesSegmentDiagramAtPointFor F S)
    (hE : SegmentQuotientExistenceFor F S) (a : Fˣ)
    (hδ : ∀ i l, (δ i l).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (δ i l) x)
    (p : P) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hc : ∀ i j : Fin m, i < j → -ε < (s i - s j).re) :
    let E := flatShape k C p
    let D := copyBlocks k δ p
    let t := copyParameter k v s p
    let ν := toGrouped k C p
    let R := groupedReversal k C p
    (∀ i j : Fin E.length, i < j → -1 < (t i - t j).re) →
      ∀ A₂ A₃, IsNormalizedValue S a (B := permutedShape E ν) R (permutedBlocks ν D) (permutedParameter ν t) A₂ →
        IsNormalizedValue S a (R * ν) D t A₃ → LinearMap.range A₂.1 ≤ LinearMap.range A₃.1 := by
  intro E D t ν R
  let nd := groupedRank C
  let kd := groupedCopies k C
  let G := segmentShape nd kd
  let e := (copyLabel k C p).symm
  let g := groupedPosition k C
  have hL : E.length = G.length := by
    change (flatShape k C p).length = ∑ j, (groupedCopies k C j + 1)
    simpa only [Fintype.card_fin] using Fintype.card_congr (e.symm.trans g)
  let e' := e.trans (finCongr hL)
  let ν' := e'.symm.trans g
  let R' := segmentReversal kd
  let δg := groupedBlocks δ
  let Dg := segmentBlocks kd δg
  let tg := segmentParameter kd (shiftedCentre k v s)
  let D' := permutedBlocks ν'⁻¹ Dg
  let t' := permutedParameter (B := G) ν'⁻¹ tg
  have hν' (x : Label k C) : ν' (e' x) = g x := by
    simp only [ν', Equiv.trans_apply, Equiv.symm_apply_apply]
  have hD' (x : Label k C) : HEq (D' (e' x)) (labelBlock k δ x) := by
    change HEq (Dg (ν' (e' x))) (labelBlock k δ x)
    rw [hν']
    exact groupedBlock_position_heq k δ x
  have ht' (x : Label k C) : t' (e' x) = labelParameter k v s x := by
    change tg (ν' (e' x)) = _
    rw [hν']
    exact groupedParameter_apply k v s x
  have hD₁ (x : Label k C) : HEq (D (e x)) (labelBlock k δ x) :=
    congr_arg_heq (labelBlock k δ) ((copyLabel k C p).apply_symm_apply x)
  have ht₁ (x : Label k C) : t (e x) = labelParameter k v s x :=
    congrArg (labelParameter k v s) ((copyLabel k C p).apply_symm_apply x)
  have hsize (x : Label k C) : E.size (e x) = (permutedShape G ν'⁻¹).size (e' x) := by
    change (C (copyLabel k C p (e x)).1.1).size (copyLabel k C p (e x)).1.2 = G.size (ν' (e' x))
    rw [show copyLabel k C p (e x) = x from (copyLabel k C p).apply_symm_apply x, hν']
    change (C x.1.1).size x.1.2 = groupedRank C ((segmentPosition kd).symm (g x)).1 + 1
    have he : (segmentPosition kd).symm (g x) = groupedPair k C x :=
      (segmentPosition kd).symm_apply_apply _
    rw [he, groupedPair_fst, groupedRank_succ, Equiv.symm_apply_apply]
  obtain ⟨hN, hB, hDheq, htheq⟩ := inducingData_heq_of_labels
    (π := D) (π' := D') (s := t) (s' := t') e e' (fun _ => rfl) hsize
    (fun x => (hD₁ x).trans (hD' x).symm) (fun x => (ht₁ x).trans (ht' x).symm)
  have hν : HEq ν ν' := by
    apply finPermutation_heq_of_val hL
    intro j
    obtain ⟨x, rfl⟩ := e.surjective j
    change (ν (e x)).val = (ν' (e' x)).val
    rw [hν']
    exact groupedPositionIn_val k C p x
  have hR : HEq R R' := by
    apply finPermutation_heq_of_val hL
    intro j
    obtain ⟨x, rfl⟩ := (groupedPositionIn k C p).surjective j
    have hl : Fin.cast hL (groupedPositionIn k C p x) = g x :=
      Fin.ext (groupedPositionIn_val k C p x)
    rw [hl]
    change (groupedPositionIn k C p (reverseLabel k C ((groupedPositionIn k C p).symm
      (groupedPositionIn k C p x)))).val = (R' (g x)).val
    rw [Equiv.symm_apply_apply, groupedPositionIn_val]
    exact congrArg Fin.val (groupedPosition_reverseLabel k C x).symm
  have hδg (j : Fin (∑ i, (C i).length)) :
      (δg j).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δg j) t := by
    let x := (factorPosition C).symm j
    have hg : groupedRank C j + 1 = (C x.1).size x.2 := groupedRank_succ j
    refine block_discrete_of_heq hg (groupedBlock_heq δ j) (hδ x.1 x.2)
  apply grouped_image_transport hN hB hDheq htheq hν hR
  intro ha
  exact discreteSeries_imageAtPoint_of_inputs hD hE a nd kd δg hδg ν'
    (groupedStart k v) (groupedCentreParameter (C := C) s) ha (shiftedCentre_gap k v s ε hv hc)

end Image

end Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement
