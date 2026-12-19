import Langlands.Endoscopy.TwistedGL.UnitaryStringRows
import Langlands.Endoscopy.TwistedGL.OrderedWeylProof
import Langlands.Algebra.MultisetOfFn
import Langlands.Representation.Classification.IrreducibleLanglandsHeadProductProof
import Langlands.Representation.Classification.MaximalConeLifting
import Langlands.Representation.Classification.SpehExistenceProof
import Langlands.Representation.Classification.SpehMultisegmentAdapters
import Langlands.Representation.Classification.SpehUnitarizabilityProof
import Langlands.Representation.Classification.SquareIntegrableBlockInductionProof
import Langlands.Representation.Classification.SupercuspidalSupportTwist
import Langlands.Representation.Parabolic.FlattenedProductInduction

/-! # Products of Speh representations as quotients of the rows of weights -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining Classification
  PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

section Products

variable (T : F.TopologicalData) {n : ℕ} (D : BlockShape n)

set_option maxHeartbeats 1200000 in
/-- A multisegment head is a quotient in any order of decreasing unitary exponents.
Here the blocks before twisting are unitary special heads. -/
private theorem quotientInWeightOrder
    (δ : Blocks.{uF, max uF uV} T D) (v : Fin D.length → ℝ)
    (Δ : Fin D.length → T.Segment.{max uF uV, uF})
    (hΔ : ∀ k, (Δ k).degree = D.size k)
    (hh : ∀ k, T.IsSegmentHead (Δ k) ((hΔ k).symm ▸ δ k))
    (hu : letI := T.topology; ∀ k, IsUnitarizable (δ k).representation)
    (hv : Antitone v)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hπ : Multisegment.IsLanglandsHead
      (List.ofFn (fun k => (Δ k).twist (v k)) : Multiset _) π) :
    letI := T.topology
    IsIrreducibleQuotient (T.twistedProductInduced D δ v).representation π.representation := by
  let := T.topology
  rcases D with ⟨m, size, hpos, hsum⟩
  change Fin m → T.Segment.{max uF uV, uF} at Δ
  change ∀ k : Fin m, (Δ k).degree = size k at hΔ
  have he : (fun k : Fin m => (Δ k).degree) = size := funext hΔ
  subst size
  let d : T.SegmentProductDatum.{max uF uV, uF} n := {
    length := m
    segments := fun k => (Δ k).twist (v k)
    degree_sum := hsum
    blocks := fun k => T.segmentFactor (δ k) (v k) }
  have hd : d.HasSegmentHeads := fun k =>
    ((segmentConstituentRealTwistCompatibility.{uF, max uF uV} F T (Δ k) (v k) (δ k)).2.1).mp
      (hh k)
  have hnorm (k : Fin d.length) : IsUnitarizable (realPowerTwist
      (T.determinantNorm (d.segments k).degree) (-v k) (d.blocks k).representation) := by
    change IsUnitarizable (realPowerTwist (T.determinantNorm (Δ k).degree) (-v k)
      (realPowerTwist (T.determinantNorm (Δ k).degree) (v k) (δ k).representation))
    rw [realPowerTwist_neg_cancel]
    exact hu k
  have hord := A6ii.isPrecedenceOrdered_of_antitone.{uF, uV} F T d hd
    (fun k => ⟨v k, (hnorm k).some⟩) hv
  obtain ⟨d', hm, ho', hh', hq⟩ := hπ
  obtain ⟨e⟩ := orderedSegmentHeadProductIndependence.{uF, max uF uV} F T n d' d ho' hord hh' hd hm
  obtain ⟨hirr, q, hqsurj, -⟩ := hq.of_equiv (SmoothRep.equivOfIso e)
  exact ⟨hirr, q, hqsurj⟩

set_option maxHeartbeats 1200000 in
/-- Apply the common determinant twist inside each group, then flatten the product. -/
private theorem flattenTwistedGroups (S : BlockRefinement D)
    (δ : ∀ a, Blocks.{uF, max uF uV} T (S a)) (v : Fin D.length → ℝ) :
    letI := T.topology
    Nonempty (T.twistedProductInduced (D.flatten S) (Parabolic.flattenedSmoothFamily F T D S δ)
      (v ∘ D.flattenOuter S) ≅ T.twistedProductInduced D
        (fun a => (T.normalizedProductInductionFunctor (S a)).obj (δ a)) v) := by
  let := T.topology
  let C := fun a => T.twistedBlocks (S a) (δ a) (fun _ => v a)
  let e := Parabolic.flattenedProductInducedEquiv F T D S C
  let g := (T.normalizedProductInductionFunctor D).mapIso (Pi.isoMk fun a =>
    normalizedProductDeterminantTwistIso (T := T) (S a) (v a) (δ a))
  refine ⟨?_ ≪≫ g.symm⟩
  exact SmoothRep.mkIso e

set_option maxHeartbeats 1500000 in
/-- The quotient criterion for a list grouped by common exponent. -/
private theorem quotientOfGroups (S : BlockRefinement D)
    (δ : ∀ a, Blocks.{uF, max uF uV} T (S a)) (v : Fin D.length → ℝ)
    (Δ : ∀ a, Fin (S a).length → T.Segment.{max uF uV, uF})
    (hΔ : ∀ a k, (Δ a k).degree = (S a).size k)
    (hh : ∀ a k, T.IsSegmentHead (Δ a k) ((hΔ a k).symm ▸ δ a k))
    (hu : letI := T.topology; ∀ a k, IsUnitarizable (δ a k).representation)
    (hv : Antitone v)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hπ : Multisegment.IsLanglandsHead
      (∑ a, ∑ k, ({(Δ a k).twist (v a)} : Multiset _)) π) :
    letI := T.topology
    IsIrreducibleQuotient (T.twistedProductInduced D
      (fun a => (T.normalizedProductInductionFunctor (S a)).obj (δ a)) v).representation
      π.representation := by
  let := T.topology
  let e := (D.flattenBlockEquiv S).symm
  obtain ⟨g⟩ := flattenTwistedGroups.{uF, uV} F T D S δ v
  apply IsIrreducibleQuotient.of_equiv (SmoothRep.equivOfIso g)
  refine quotientInWeightOrder.{uF, uV} F T (D.flatten S)
    (Parabolic.flattenedSmoothFamily F T D S δ) (v ∘ D.flattenOuter S)
    (fun k => Δ (e k).1 (e k).2) (fun k => hΔ _ _) (fun k => hh _ _) (fun k => hu _ _)
    (hv.comp_monotone (D.flattenOuter_mono S)) π ?_
  rw [SegmentProductCuspidalEmbedding.ofFn_multiset_eq_sum]
  have he := e.sum_comp (fun x => ({(Δ x.1 x.2).twist (v x.1)} : Multiset _))
  rw [Fintype.sum_sigma] at he
  rw [← he] at hπ
  exact hπ

end Products

namespace Strings

variable {N : ℕ} {B : BlockShape N} (A : Strings B)

/-- Counting occurrences first by weight and then by summand gives the same sum
as counting the individual positions in each centered string. -/
private theorem sumByWeight (i : Fin B.length) {M : Type*} [AddCommMonoid M]
    (f : Fin (A.count i) → ℝ → M) :
    ∑ a : Fin (A.rows i).length, ∑ k : Fin (A.levelRefinement i a).length,
        f (A.fineLabel i (A.levelIndex i a k).val).1 (A.rowWeights i a) =
      ∑ j : Fin (A.count i), ∑ k : Fin (A.degree i j), f j (A.stringExponents i j k) := by
  let w (l : Fin (A.fine i).length) := A.weight i (A.fineLabel i l)
  let g (l : Fin (A.fine i).length) := f (A.fineLabel i l).1 ((w l : ℝ) / 2)
  have hlevel (a : Fin (A.rows i).length) :
      ∑ k : Fin (A.levelRefinement i a).length,
        f (A.fineLabel i (A.levelIndex i a k).val).1 (A.rowWeights i a) =
      ∑ l ∈ A.atLevel i a, g l := by
    refine Eq.trans ?_ ((A.atLevel i a).sum_attach g)
    refine Fintype.sum_equiv (A.levelIndex i a) _ _ fun k => ?_
    have hk : w (A.levelIndex i a k).val = (A.levels i a).val :=
      (Finset.mem_filter.mp (A.levelIndex i a k).property).2
    dsimp only [g]
    rw [hk]
    rfl
  have hw : ∀ l ∈ (Finset.univ : Finset (Fin (A.fine i).length)), w l ∈ A.support i :=
    fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ (A.fineLabel i l))
  have hall : ∑ a : Fin (A.rows i).length, ∑ l ∈ A.atLevel i a, g l = ∑ l, g l := by
    refine ((A.levels i).sum_comp (fun a => ∑ l with w l = a.val, g l)).trans ?_
    refine ((A.support i).sum_attach (fun a => ∑ l with w l = a, g l)).trans ?_
    exact Finset.sum_fiberwise_of_maps_to hw g
  simp_rw [hlevel]
  rw [hall]
  let r (x : A.Position i) := f x.1 (A.stringExponents i x.1 x.2)
  refine (Fintype.sum_equiv (A.fineLabel i) g r ?_).trans (Fintype.sum_sigma r)
  intro l
  dsimp only [g, r, w, weight, stringExponents]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1500000 in
/-- Each untwisted weight space contributes a tempered product. -/
private theorem temperedWeights (τ : A.Series.{uF, uV} F) (hτ : A.DiscreteSeries F τ) :
    TemperedRows F B A.rows (A.weightBlocks F τ) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  intro i a
  have h := squareIntegrableBlockInduction.{uF, uV} F T _ ((A.rows i).positive a)
    (A.levelRefinement i a) (fun k => τ i (A.fineLabel i (A.levelIndex i a k).val).1)
    (fun k => by
      have hd := hτ i (A.fineLabel i (A.levelIndex i a k).val).1
      exact ⟨hd.1, hd.2.2, hd.2.1⟩)
  exact ⟨h.1, (CuspidalSupport.cuspidalEmbedding.{uF, max uF uV} F T _
    (A.weightBlocks F τ i a) h.1).1, h.2.2⟩

set_option maxHeartbeats 2000000 in
/-- Every product of the given Speh representatives carries the multisegment
of its row and is a unitarizable quotient in decreasing weight order. -/
private theorem spehRowQuotients (τ : A.Series.{uF, uV} F) (J : A.Factors.{uF, uV} F)
    (hJ : A.IsSpehFamily F τ J) :
    UnitaryRowQuotients F B A.rows (A.weightBlocks F τ) A.rowWeights (A.rowProducts F J) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  intro i
  let d := A.spehDatum F τ i
  have hp := bernsteinUnitaryProductIrreducibility.{uF, uV} F T (B.size i)
    (A.stringShape i) (J i) fun j => ⟨(hJ i j).2.1.1,
      spehUnitarizability.{uF, uV} F T (d j) (hJ i j).1 (J i j) (hJ i j)⟩
  refine ⟨?_, hp.2⟩
  choose Δ hΔ hh using fun j => (d j).exists_segmentHead (hJ i j).1
  have hhead := irreducibleLanglandsHeadProduct.{uF, uV} F T (B.size i) (A.stringShape i)
    (fun j => spehSegmentMultisegment (Δ j) (A.degree i j)) (J i)
    (fun j => SpehDatum.IsSpeh.isLanglandsHead (d j) (Δ j) (hΔ j) (hh j) (hJ i j)) hp.1
  have hv : Antitone (A.rowWeights i) := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    exact_mod_cast (A.levels_strictAnti i).antitone hab
  let jAt (a : Fin (A.rows i).length) (k : Fin (A.levelRefinement i a).length) :=
    (A.fineLabel i (A.levelIndex i a k).val).1
  refine quotientOfGroups.{uF, uV} F T (A.rows i) (A.levelRefinement i)
    (fun a k => τ i (jAt a k)) (A.rowWeights i) (fun a k => Δ (jAt a k))
    (fun a k => hΔ (jAt a k)) (fun a k => hh (jAt a k))
    (fun a k => (hJ i (jAt a k)).1.2.1) hv (A.rowProducts F J i) ?_
  have hm := A.sumByWeight i (fun j s => ({(Δ j).twist s} : Multiset _))
  simp only [spehSegmentMultisegment, SegmentProductCuspidalEmbedding.ofFn_multiset_eq_sum] at hhead
  exact (congrArg (fun m => Multisegment.IsLanglandsHead (T := T) m (A.rowProducts F J i))
    hm).mpr hhead

end Strings

/-- The Levi quotients of the centered strings in AGIKMS §3.3. -/
theorem unitaryStringRows : UnitaryStringRowsStatement.{uF, uV} := by
  intro p _ F _ _ N B A τ hτ
  refine ⟨A.temperedWeights F τ hτ, ?_, A.spehRowQuotients F τ⟩
  choose J hJ using fun i j => spehExistenceUniqueness.{uF, uV} F F.canonicalTopologicalData
    (A.spehDatum F τ i j) (hτ i j)
  exact ⟨J, hJ⟩

end Langlands.Endoscopy.TwistedGL
