import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductSocleProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductEmbeddingStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDerivativeConstituentSupport
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeExactnessProof
import Langlands.Representation.Derivative.GeneralLinearDerivativeFiniteLengthProof
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor

/-! Highest derivatives of ordered products and their irreducible subrepresentations. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open Langlands.Classification (IsIrreducibleSubrepresentation)
open Langlands.Derivative.LevelCalculus (map_injective_of_exact nontrivial_iff_of_iso)
open SegmentProductDerivativeConstituentSupport (product_support_and_finiteLength)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)

/-- Positive-order nonvanishing of the mirabolic restriction is nonvanishing
of the corresponding general-linear derivative. -/
theorem hasNonzeroDerivative_restriction_iff {N k : ℕ} (hk : 0 < k ∧ k ≤ N + 1) :
    letI := T.topology
    ∀ A : SmoothRep.{0,uF,uV} ℂ (GeneralLinear (N + 1) F.Carrier),
      HasNonzeroDerivative T ψ ((generalLinearRestriction T N).obj A) k ↔
        Nontrivial ((generalLinearDerivative T ψ (N + 1) k hk.2).obj A) := by
  let _ := T.topology
  intro A
  exact (hasNonzeroDerivative_iff T ψ hk _).trans
    (nontrivial_iff_of_iso ((generalLinearRestrictionDerivativeIso T ψ N k hk).app A))

set_option maxHeartbeats 1000000 in
/-- The highest derivative of an ordered segment product is the ordered product
of its truncated segments. Each irreducible subrepresentation has the same
level as the product. -/
theorem orderedSegmentProduct_highestDerivative
    (hHom : SegmentSocleProductHomogeneityStatement.{uF,uV} F T)
    (hProd : SegmentSocleProductHighestDerivativeStatement.{uF,uV} F T)
    (N : ℕ) (d : SegmentProductDatum.{uV,uF} T (N + 1))
    (ho : d.IsPrecedenceOrdered) (hd : d.HasSegmentSocles) :
    letI := T.topology
    ∃ (k : ℕ) (hk : 0 < k ∧ k ≤ N + 1)
      (d' : SegmentProductDatum.{uV,uF} T (N + 1 - k)),
      d'.IsPrecedenceOrdered ∧ d'.HasSegmentSocles ∧
        Nonempty ((generalLinearDerivative T ψ (N + 1) k hk.2).obj d.induced ≅ d'.induced) ∧
        (∀ i hi, k < i →
          Subsingleton ((generalLinearDerivative T ψ (N + 1) i hi).obj d.induced)) ∧
        ∀ A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (N + 1) F.Carrier),
          IsIrreducibleSubrepresentation d.induced.representation A.representation →
            level T ψ ((generalLinearRestriction T N).obj A) = k := by
  let _ := T.topology
  let k := ∑ i, (d.segments i).rank
  have hk : k ≤ N + 1 := by
    calc
      k ≤ ∑ i, (d.segments i).degree := Finset.sum_le_sum fun i _ =>
        Nat.le_mul_of_pos_left _ (d.segments i).length_pos
      _ = N + 1 := d.degree_sum
  have hlen : 0 < d.length := by
    by_contra! h
    have hl : d.length = 0 := by omega
    have hz : (∑ i, (d.segments i).degree) = 0 := by simp [hl]
    exact Nat.succ_ne_zero N (d.degree_sum.symm.trans hz)
  have hk₀ : 0 < k := by
    have : Nonempty (Fin d.length) := ⟨⟨0, hlen⟩⟩
    exact Finset.sum_pos (fun i _ => (d.segments i).rank_pos) Finset.univ_nonempty
  obtain ⟨hAbove, ⟨d', hList, hd', ⟨e⟩⟩, _⟩ := hProd ψ (N + 1) d hd k hk rfl
  have hfree := cuspidalIntegralTwistFreeness.{uF,uV} T
  have ho' : d'.IsPrecedenceOrdered := by
    apply (isPrecedenceOrdered_iff_list d'.segments).mpr
    change List.ofFn d'.segments = (List.ofFn d.segments).filterMap SegmentContentShift.lower at hList
    rw [hList]
    exact precedenceOrderedList_filterMap_lower hfree (List.ofFn d.segments)
      ((isPrecedenceOrdered_iff_list d.segments).mp ho)
  have hLevel : level T ψ ((generalLinearRestriction T N).obj d.induced) = k := by
    refine (level_eq_iff T ψ hk₀ _).2 ⟨hk, ?_, ?_⟩
    · exact (hasNonzeroDerivative_restriction_iff T ψ ⟨hk₀, hk⟩ _).2
        ((nontrivial_iff_of_iso e).2 (segmentSocleProduct_nontrivial T d' hd'))
    · intro j hkj hj hnz
      exact (not_nontrivial_iff_subsingleton.mpr (hAbove j hj hkj)) <|
        (hasNonzeroDerivative_restriction_iff T ψ ⟨by omega, hj⟩ _).1 hnz
  refine ⟨k, ⟨hk₀, hk⟩, d', ho', hd', ⟨e⟩, hAbove, ?_⟩
  rintro A ⟨hA, f, hf⟩
  let h := SmoothRep.ofHom f
  let R := generalLinearRestriction T N
  have hR : Function.Injective (SmoothRep.hom (R.map h)) :=
    map_injective_of_exact (generalLinearRestriction_mapsShortExact F T N) h hf
  have hN : Nontrivial (R.obj A) := by
    let _ := hA
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (N + 1) F.Carrier))
      A.representation.asModule
  have hS := hHom ψ N d hd (precedenceOrdered_endpointSeparated hfree d.segments ho)
  exact (LevelCalculus.level_eq_of_isHomogeneous T ψ hS _ hR hN).trans hLevel

/-- Every derivative preserves finite length. The initial segment-product
embedding reduces irreducible inputs to derivative finite length for products. -/
theorem segmentDerivative_preservesFiniteLength
    (hEmb : SegmentSocleProductEmbeddingStatement.{uF,uV})
    (hSeg : SegmentSocleDerivativeStatement.{uF,max uF uV})
    (n k : ℕ) (hk : k ≤ n) :
    letI := T.topology
    SmoothRep.PreservesFiniteLength
      (generalLinearDerivative.{uF,max uF uV} T ψ n k hk) := by
  let _ := T.topology
  let J := generalLinearDerivative.{uF,max uF uV} T ψ n k hk
  have hJ := generalLinearDerivativeExactness.{uF,max uF uV} F T ψ n k hk
  intro A hA
  apply Langlands.Derivative.map_hasFiniteLength_of_isIrreducible hJ _ A hA
  intro C hC
  obtain ⟨d, hsoc, _, f, hf⟩ := hEmb F T n C hC
  have hL : (J.obj d.induced).HasFiniteLength :=
    (product_support_and_finiteLength T hSeg ψ d.length d rfl hsoc k hk).1
  have hsub : SmoothRep.IsSubquotient C d.induced :=
    SmoothRep.IsSubrepresentation.isSubquotient ⟨SmoothRep.ofHom f, hf⟩
  exact SmoothRep.hasFiniteLength_of_isSubquotient hL (ExactSmoothTransport.map_isSubquotient J hJ hsub)

end Langlands.AllFieldBZ.Classification
