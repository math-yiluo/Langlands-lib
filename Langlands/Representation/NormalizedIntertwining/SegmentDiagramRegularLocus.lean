import Langlands.Representation.NormalizedIntertwining.AffineRestriction
import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.SegmentDiagram
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy
import Langlands.Representation.Classification.LeviDiscreteSeriesTemperedProof

/-!
# A regular parameter for the last full operator of the segment diagram

Refinement moves whole lists of inner blocks. The inversion inequalities
for tempered induction therefore follow from a gap between the outer
parameters. For the reversed segment parameter, such gaps are obtained by
choosing well separated segment centers.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

/-- Every inversion of the lift of `σ` comes from an inversion of `σ` on the
outer blocks of the two indices. -/
theorem mem_permutationInversions_of_refined {N : ℕ} (B : BlockShape N)
    (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))
    (a b : Fin (B.flatten S).length)
    (h : (a, b) ∈ permutationInversions (B.flatten S).length (refinedPermutation B S σ)) :
    (((B.flattenBlockEquiv S).symm a).1, ((B.flattenBlockEquiv S).symm b).1) ∈
      permutationInversions B.length σ := by
  let B' := permutedShape B σ
  let S' : BlockRefinement B' := fun i => S (σ⁻¹ i)
  let r := Equiv.sigmaCongrLeft (β := fun i : Fin B.length => Fin (S i).length) σ.symm
  let x := r.symm ((B.flattenBlockEquiv S).symm a)
  let y := r.symm ((B.flattenBlockEquiv S).symm b)
  have hx : r x = (B.flattenBlockEquiv S).symm a := r.apply_symm_apply _
  have hy : r y = (B.flattenBlockEquiv S).symm b := r.apply_symm_apply _
  obtain ⟨hab, hba⟩ := (mem_permutationInversions_iff _ _ _).mp h
  have hsrc : B.flattenBlockEquiv S (r x) < B.flattenBlockEquiv S (r y) := by
    simpa only [hx, hy, Equiv.apply_symm_apply] using hab
  have hdst : B'.flattenBlockEquiv S' y < B'.flattenBlockEquiv S' x := by
    change (B'.flattenBlockEquiv S' y).val < (B'.flattenBlockEquiv S' x).val at hba
    exact hba
  have hs := (B.flattenBlockEquiv_lt_iff S _ _).mp hsrc
  have ht := (B'.flattenBlockEquiv_lt_iff S' _ _).mp hdst
  change σ⁻¹ x.1 < σ⁻¹ y.1 ∨ (σ⁻¹ x.1 = σ⁻¹ y.1 ∧ x.2.val < y.2.val) at hs
  rw [mem_permutationInversions_iff, ← hx, ← hy]
  change σ⁻¹ x.1 < σ⁻¹ y.1 ∧ σ (σ⁻¹ y.1) < σ (σ⁻¹ x.1)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rcases hs with hs | ⟨heq, hs⟩
  · refine ⟨hs, ?_⟩
    rcases ht with ht | ⟨heq, _⟩
    · exact ht
    · exact (hs.ne (congrArg (⇑σ⁻¹) heq.symm)).elim
  · have heq' : x.1 = y.1 := (Equiv.injective σ.symm) heq
    rcases ht with ht | ⟨_, ht⟩
    · exact (ht.ne heq'.symm).elim
    · exact (lt_asymm hs ht).elim

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

set_option maxHeartbeats 1000000 in
/-- A gap of at least one on the coarse inversions implies holomorphy
for blocks refined into tempered factors with real shifts of size less
than one half. -/
theorem isNormalizedHolomorphicAt_of_temperedRefinement
    (hR : RefinedIntertwiningAtPointStatement.{uF, uV})
    (hT : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (S : BlockRefinement B) (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (δ i j).representation)
    (hv : ∀ i j, |v i j| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hgap : ∀ ij ∈ permutationInversions B.length σ, 1 ≤ (s ij.1 - s ij.2).re) :
    IsNormalizedHolomorphicAt F ψ ν σ π s := by
  let e := B.flattenBlockEquiv S
  let D := Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ
  let t (a : Fin (B.flatten S).length) : ℂ :=
    s (e.symm a).1 + (v (e.symm a).1 (e.symm a).2 : ℂ)
  have hD (a : Fin (B.flatten S).length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (D a).representation ∧ (D a).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (D a).representation :=
    hδ (e.symm a).1 (e.symm a).2
  have hpos : ∀ ij ∈ permutationInversions (B.flatten S).length (refinedPermutation B S σ),
      0 ≤ (t ij.1 - t ij.2).re := by
    rintro ⟨a, b⟩ hab
    have h := hgap _ (mem_permutationInversions_of_refined B S σ a b hab)
    have ha := (abs_lt.mp (hv (e.symm a).1 (e.symm a).2)).1
    have hb := (abs_lt.mp (hv (e.symm b).1 (e.symm b).2)).2
    simp only [Complex.sub_re] at h
    simp only [t, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    linarith
  have hFine := (hT p F ψ ν N (B.flatten S) D hD (refinedPermutation B S σ) t hpos).1
  exact (hR p F ψ ν N B π S δ v hπ (fun i j => ⟨(hδ i j).1, (hδ i j).2.1⟩)
    hiso σ s hFine).1

private theorem segmentReversal_inv_position {m : ℕ} (k : Fin m → ℕ)
    (i : Fin m) (c : Fin (k i + 1)) :
    (segmentReversal k)⁻¹ (segmentPosition k ⟨i, c⟩) = segmentPosition k ⟨i, Fin.revPerm c⟩ := by
  apply (segmentReversal k).injective
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, segmentReversal_position]
  change segmentPosition k ⟨i, c⟩ = segmentPosition k ⟨i, c.rev.rev⟩
  rw [Fin.rev_rev]

private theorem segmentParameter_position {m : ℕ} (k : Fin m → ℕ) (t : Fin m → ℂ)
    (i : Fin m) (c : Fin (k i + 1)) :
    segmentParameter k t (segmentPosition k ⟨i, c⟩) =
      (((k i : ℝ) / 2 - (c.val : ℝ) : ℝ) : ℂ) + t i :=
  congrArg (fun q : Σ a, Fin (k a + 1) =>
    (((k q.1 : ℝ) / 2 - (q.2.val : ℝ) : ℝ) : ℂ) + t q.1)
    ((segmentPosition k).symm_apply_apply ⟨i, c⟩)

/-- Reversal in one segment exchanges parameters at least one unit apart in
decreasing real order, independently of the segment center. -/
theorem segmentParameter_reversal_gap {m : ℕ} (k : Fin m → ℕ) (t : Fin m → ℂ)
    (q : Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)))
    (hq : q ∈ permutationInversions (∑ i, (k i + 1)) (segmentReversal k)) :
    1 ≤ (segmentParameter k t q.1 - segmentParameter k t q.2).re := by
  obtain ⟨x, y⟩ := q
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective x
  obtain ⟨⟨j, d⟩, rfl⟩ := (segmentPosition k).surjective y
  obtain ⟨rfl, hlt⟩ := (mem_segmentReversal_inversions_positions k i j c d).mp hq
  have h₁ : c.val + 1 ≤ d.val := hlt
  have h₂ : (c.val : ℝ) + 1 ≤ (d.val : ℝ) := by exact_mod_cast h₁
  simp only [segmentParameter_position, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  linarith

/-- With the order inside each segment preserved by `σ`, choose real segment
centers so that the reversed segment parameter has a gap of at least one
on all inversions of `σ`. -/
theorem exists_segmentParameter_reversal_separated {m : ℕ} (n k : Fin m → ℕ)
    (σ : Equiv.Perm (Fin (segmentShape n k).length))
    (hσ : ∀ (i : Fin m) (c d : Fin (k i + 1)), c < d →
      σ (segmentPosition k ⟨i, c⟩) < σ (segmentPosition k ⟨i, d⟩)) :
    ∃ t : Fin m → ℂ, ∀ ij ∈ permutationInversions (segmentShape n k).length σ,
      1 ≤ (permutedParameter (B := segmentShape n k) (segmentReversal k) (segmentParameter k t) ij.1 -
        permutedParameter (B := segmentShape n k) (segmentReversal k) (segmentParameter k t) ij.2).re := by
  let M : ℝ := (∑ i, k i : ℕ)
  let t (i : Fin m) : ℂ := (-(M + 1) * (i.val : ℝ) : ℝ)
  refine ⟨t, ?_⟩
  rintro ⟨a, b⟩ hp
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective a
  obtain ⟨⟨j, d⟩, rfl⟩ := (segmentPosition k).surjective b
  obtain ⟨hab, hba⟩ := (mem_permutationInversions_iff _ _ _).mp hp
  have hij : i < j := by
    rcases (BlockShape.finSigmaFinEquiv_lt_iff (L := fun i => k i + 1) ⟨i, c⟩ ⟨j, d⟩).mp hab with
      hij | ⟨heq, hcd⟩
    · exact hij
    · change i = j at heq
      subst j
      exact (lt_asymm (hσ i c d hcd) hba).elim
  have hgap : (1 : ℝ) ≤ (j.val : ℝ) - i.val := by
    have hnat : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (Nat.add_comm i.val 1 ▸ hnat))
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hk (i : Fin m) : (k i : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (k j))
      (Finset.mem_univ i)
  have hc : ((Fin.revPerm c).val : ℝ) ≤ k i := by
    exact_mod_cast Nat.le_of_lt_succ (Fin.revPerm c).isLt
  have hd : ((Fin.revPerm d).val : ℝ) ≤ k j := by
    exact_mod_cast Nat.le_of_lt_succ (Fin.revPerm d).isLt
  have hsep := mul_le_mul_of_nonneg_left hgap (show 0 ≤ M + 1 by linarith)
  rw [mul_one, mul_sub] at hsep
  change 1 ≤
    (segmentParameter k t ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, c⟩)) -
      segmentParameter k t ((segmentReversal k)⁻¹ (segmentPosition k ⟨j, d⟩))).re
  rw [segmentReversal_inv_position, segmentReversal_inv_position]
  simp only [segmentParameter_position, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, t]
  linarith [hk i, hk j, show (0 : ℝ) ≤ ((Fin.revPerm c).val : ℝ) by positivity,
    show (0 : ℝ) ≤ ((Fin.revPerm d).val : ℝ) by positivity]

/-- Reindexing segment parameters preserves their affine form with integral
linear part. -/
theorem segmentParameter_reindex_affine {m : ℕ} (k : Fin m → ℕ) {ι : Type}
    (r : ι → Fin (∑ i, (k i + 1))) (t : Fin m → ℂ) :
    (fun a => segmentParameter k t (r a)) = fun a =>
      segmentParameter k 0 (r a) +
        ∑ i, Int.cast (if i = ((segmentPosition k).symm (r a)).1 then 1 else 0) * t i := by
  funext a
  rw [Finset.sum_eq_single (((segmentPosition k).symm (r a)).1)]
  · simp [segmentParameter]
  · intro j _ hj
    simp [hj]
  · simp

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1300000 in
/-- The restricted internal reversal is holomorphic at every segment center
when the blocks admit tempered refinements with shifts of modulus less than one half. -/
theorem isHolomorphicAt_restricted_segmentReversal_of_temperedRefinement
    (hR : RefinedIntertwiningAtPointStatement.{uF, uV})
    (hT : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} {m : ℕ} (k : Fin m → ℕ)
    (hB : B.length = ∑ i, (k i + 1))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (S : BlockRefinement B) (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (δ i j).representation)
    (hv : ∀ i j, |v i j| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
    (σ : Equiv.Perm (Fin B.length))
    (hσ : ∀ j, Fin.cast hB (σ j) = segmentReversal k (Fin.cast hB j))
    (s : Fin m → ℂ) :
    IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation.{uF, uV} F ψ ν (B := B) σ π)
        (fun t (j : Fin B.length) => segmentParameter k t (Fin.cast hB j))) s := by
  let θ (t : Fin m → ℂ) (j : Fin B.length) := segmentParameter k t (Fin.cast hB j)
  have hgap (q) (hq : q ∈ permutationInversions B.length σ) :
      1 ≤ (θ s q.1 - θ s q.2).re := by
    obtain ⟨x, y⟩ := q
    obtain ⟨hxy, hyx⟩ := (mem_permutationInversions_iff _ _ _).mp hq
    have hInv : (Fin.cast hB x, Fin.cast hB y) ∈
        permutationInversions _ (segmentReversal k) := by
      refine (mem_permutationInversions_iff _ _ _).mpr ⟨(Fin.cast_lt_cast hB).mpr hxy, ?_⟩
      rw [← hσ, ← hσ]
      exact (Fin.cast_lt_cast hB).mpr hyx
    change 1 ≤ (segmentParameter k s (Fin.cast hB x) - segmentParameter k s (Fin.cast hB y)).re
    exact segmentParameter_reversal_gap k s (Fin.cast hB x, Fin.cast hB y) hInv
  obtain ⟨P, hP, hs⟩ := isNormalizedHolomorphicAt_of_temperedRefinement hR hT ψ ν
    π hπ S δ v hδ hv hiso σ (θ s) hgap
  exact isHolomorphicAt_restricted_of_isRegularAt hP θ
    (fun j => segmentParameter k 0 (Fin.cast hB j))
    (fun j i => if i = ((segmentPosition k).symm (Fin.cast hB j)).1 then 1 else 0)
    (segmentParameter_reindex_affine k (Fin.cast hB)) hs

set_option maxHeartbeats 1000000 in
/-- The operator on the reversed segment parameter admits a restricted
presentation when its blocks are products of tempered factors with real
shifts of absolute value less than one half. -/
theorem exists_normalizedPresentation_restricted_to_reversedSegments
    (hR : RefinedIntertwiningAtPointStatement.{uF, uV})
    (hT : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} {m : ℕ} (n k : Fin m → ℕ)
    (hB : B.length = (segmentShape n k).length)
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (S : BlockRefinement B) (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
    (v : ∀ i, Fin (S i).length → ℝ)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (δ i j).representation)
    (hv : ∀ i j, |v i j| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
    (σ : Equiv.Perm (Fin B.length))
    (hσ : ∀ (i : Fin m) (c d : Fin (k i + 1)), c < d →
      σ (Fin.cast hB.symm (segmentPosition k ⟨i, c⟩)) <
        σ (Fin.cast hB.symm (segmentPosition k ⟨i, d⟩))) :
    ∃ Q, IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := B) σ π)
      (fun t a => segmentParameter k t ((segmentReversal k)⁻¹ (Fin.cast hB a))) Q := by
  let σ₀ := (finCongr hB.symm).trans (σ.trans (finCongr hB))
  have hσ₀ (i : Fin m) (c d : Fin (k i + 1)) (h : c < d) :
      σ₀ (segmentPosition k ⟨i, c⟩) < σ₀ (segmentPosition k ⟨i, d⟩) := by
    change (σ (Fin.cast hB.symm (segmentPosition k ⟨i, c⟩))).cast hB <
      (σ (Fin.cast hB.symm (segmentPosition k ⟨i, d⟩))).cast hB
    exact (Fin.cast_lt_cast hB).mpr (hσ i c d h)
  obtain ⟨t, ht⟩ := exists_segmentParameter_reversal_separated n k σ₀ hσ₀
  let r (a : Fin B.length) := (segmentReversal k)⁻¹ (Fin.cast hB a)
  let θ (t : Fin m → ℂ) (a : Fin B.length) := segmentParameter k t (r a)
  have hgap : ∀ ij ∈ permutationInversions B.length σ, 1 ≤ (θ t ij.1 - θ t ij.2).re := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := (mem_permutationInversions_iff _ _ _).mp hab
    apply ht (Fin.cast hB a, Fin.cast hB b)
    simpa only [mem_permutationInversions_iff, Prod.fst, Prod.snd, σ₀, Equiv.trans_apply,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.cast_lt_cast] using And.intro ha hb
  obtain ⟨P, hP, htP⟩ := isNormalizedHolomorphicAt_of_temperedRefinement hR hT ψ ν
    π hπ S δ v hδ hv hiso σ (θ t) hgap
  obtain ⟨Q, hQ, _⟩ := isHolomorphicAt_restricted_of_isRegularAt hP θ
    (fun a => segmentParameter k 0 (r a))
    (fun a i => if i = ((segmentPosition k).symm (r a)).1 then 1 else 0)
    (segmentParameter_reindex_affine k r) htP
  exact ⟨Q, hQ⟩

set_option maxHeartbeats 1500000 in
/-- The last full operator of the generic segment diagram has a restricted
presentation. The real shifts need only satisfy the half-unit bounds from the
block refinements. -/
theorem genericSegmentDiagram_exists_finalPresentation
    (hR : RefinedIntertwiningAtPointStatement.{uF, uV})
    (hT : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {m : ℕ} (n k : Fin m → ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Whittaker.IsGeneric ψ (n i) (π i).representation)
    (R : ∀ i, BlockShape (n i + 1))
    (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (R i))
    (v : ∀ i, Fin (R i).length → ℝ)
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i j).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i j).representation)
    (hv : ∀ i j, |v i j| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (R i) (δ i) (v i)))
    (w' σ : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hσ : ∀ (i : Fin m) (c d : Fin (k i + 1)), c < d →
      σ (segmentPosition k ⟨i, c⟩) < σ (segmentPosition k ⟨i, d⟩)) :
    let S := segmentShape n k
    let w := segmentReversal k
    let S' := permutedShape S w'⁻¹
    let B := permutedShape S' (w * w')
    let π' := permutedBlocks (B := S) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)
    let ρ := permutedBlocks (B := S') (w * w') π'
    let lam := fun t => permutedParameter (B := S') (w * w')
      (permutedParameter (B := S) w'⁻¹ (segmentParameter k t))
    ∃ Q, IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := B) σ ρ) lam Q := by
  intro S w S' B π' ρ lam
  let a (j : Fin B.length) := ((segmentPosition k).symm (w' ((w * w')⁻¹ j))).1
  have hρ (j : Fin B.length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ j).representation ∧ (ρ j).IsAdmissible :=
    ⟨(hπ (a j)).1, (hπ (a j)).2.1⟩
  have htemp (i : Fin m) (j : Fin (R i).length) :
      letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered (δ i j).representation := by
    let := F.canonicalTopologicalData.topology
    have := F.canonicalTopologicalData.generalLinearTopologicalGroup ((R i).size j)
    let := F.canonicalTopologicalData.centralQuotientMeasurableSpace ((R i).size j)
    have := F.canonicalTopologicalData.centralQuotientBorelSpace ((R i).size j)
    intro μ _
    exact isTemperedModCenter_of_squareIntegrable μ ((hδ i j).2 μ)
  let R' : BlockRefinement B := fun j => R (a j)
  let Δ : ∀ j, Blocks.{uF, max uF uV} F.canonicalTopologicalData (R' j) := fun j => δ (a j)
  let v' (j : Fin B.length) : Fin (R' j).length → ℝ := v (a j)
  have hΔ (j : Fin B.length) (l : Fin (R' j).length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Δ j l).representation ∧ (Δ j l).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (Δ j l).representation :=
    ⟨(hδ (a j) l).1, (hδ (a j) l).2.isAdmissible, htemp (a j) l⟩
  have hreg := exists_normalizedPresentation_restricted_to_reversedSegments
    hR hT ψ ν (B := B) n k rfl ρ hρ R' Δ v' hΔ (fun j l => hv (a j) l)
    (fun j => hiso (a j)) σ hσ
  have hparam : (fun t (j : Fin B.length) => segmentParameter k t (w⁻¹ j)) = lam := by
    funext t j
    change segmentParameter k t (w⁻¹ j) = segmentParameter k t (w' ((w * w')⁻¹ j))
    rw [mul_inv_rev]
    change segmentParameter k t (w.symm j) = segmentParameter k t (w' (w'.symm (w.symm j)))
    rw [Equiv.apply_symm_apply]
  rw [← hparam]
  exact hreg

end Langlands.NormalizedIntertwining
