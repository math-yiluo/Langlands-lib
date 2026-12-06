import Langlands.Representation.Aubert.LocalFieldSegmentMonomialSpanningStatement
import Langlands.Representation.Aubert.LocalFieldSegmentMonomialTriangularityProof
import Langlands.Representation.Aubert.LocalFieldOrderedProductClass

/-! Integral spanning from the triangular class expansion of ordered products. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.Aubert.LocalFieldGraded

open GeneralLinear SmoothRep
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open SmoothRep.FiniteLengthGrothendieckGroup
open SmoothRep.IrreducibleGrothendieckProof (factorMap factorMap_comp_realize realize_comp_factorMap)
open VirtualRepresentation (generator)

universe u v

variable {K : LocalFieldPackage.{u}} (T : K.TopologicalData)

private theorem monomial_eq_list_prod
    (hX : LocalFieldBinaryProductExactLengthStatement.{u,v})
    (L : List (ActualSegmentSocle.{u,v} T)) :
    letI := T.topology
    letI := inductionRing.{u,v} T
    segmentSocleMonomial T hX L = (L.map (segmentSocleGenerator T)).prod := by
  let := T.topology
  let := inductionRing.{u,v} T
  induction L with
  | nil => rfl
  | cons A L ih =>
    change multiplication T hX (segmentSocleGenerator T A) (segmentSocleMonomial T hX L) =
      (segmentSocleGenerator T A) * (L.map (segmentSocleGenerator T)).prod
    rw [ih]
    -- Proof irrelevance identifies the supplied witness with the ring's witness.
    rfl

private theorem orderedProduct_class_mem_monomialSpan {n : ℕ} (hn : 0 < n)
    (hX : LocalFieldBinaryProductExactLengthStatement.{u,v})
    (d : SegmentProductDatum.{max u v,u} T n) (hd : d.HasSegmentSocles)
    (hL : letI := T.topology; d.induced.HasFiniteLength) :
    letI := T.topology
    inclusion T n (ofRepresentation d.induced hL) ∈
      Submodule.span ℤ (Set.range (segmentSocleMonomial T hX)) := by
  let := T.topology
  let := inductionRing.{u,v} T
  let A (i : Fin d.length) : ActualSegmentSocle.{u,v} T := ⟨d.segments i, d.blocks i, hd i⟩
  have hI (i : Fin d.length) : (d.blocks i).IsIrreducible := by
    obtain ⟨_, _, hi⟩ := hd i
    exact hi.1
  have hp : inclusion T n (ofRepresentation d.induced hL) =
      ∏ i, segmentSocleGenerator T (A i) :=
    orderedProduct_class.{u,v} T hn d.shape d.blocks hI hL
  apply Submodule.subset_span
  refine ⟨List.ofFn A, ?_⟩
  rw [monomial_eq_list_prod T hX, List.map_ofFn, List.prod_ofFn]
  exact hp.symm

private theorem inclusion_mem_of_constituents {n : ℕ} :
    letI := T.topology
    ∀ (S : Submodule ℤ (GradedGrothendieckGroup.{u,v} T))
      (x : GeneralLinear.FiniteLengthGrothendieckGroup.{v,u} n K.Carrier),
      (∀ c ∈ (factorMap x).support,
        inclusion T n (GeneralLinear.realizeIrreducibles n K.Carrier (generator c)) ∈ S) →
      inclusion T n x ∈ S := by
  classical
  let := T.topology
  intro S x h
  let m := factorMap x
  have hx : GeneralLinear.realizeIrreducibles n K.Carrier m = x :=
    LinearMap.congr_fun realize_comp_factorMap x
  rw [← hx, ← Finsupp.sum_single m, map_finsuppSum, map_finsuppSum]
  refine S.sum_mem fun c hc => ?_
  change inclusion T n (GeneralLinear.realizeIrreducibles n K.Carrier
    (Finsupp.single c (m c))) ∈ S
  have hsingle : Finsupp.single c (m c) = m c • generator c := by simp [generator]
  rw [hsingle, map_smul, map_smul]
  exact S.smul_mem _ (h c hc)

private theorem positive_basis_mem_monomialSpan
    (hX : LocalFieldBinaryProductExactLengthStatement.{u,v})
    (hTriangular : LocalFieldSegmentMonomialTriangularityStatement.{u,v})
    {n : ℕ} (hn : 0 < n) :
    letI := T.topology
    ∀ c : GeneralLinear.IrreducibleIsoClass.{v,u} n K.Carrier,
      inclusion T n (GeneralLinear.realizeIrreducibles n K.Carrier (generator c)) ∈
        Submodule.span ℤ (Set.range (segmentSocleMonomial T hX)) := by
  classical
  let := T.topology
  intro c
  let S := Submodule.span ℤ (Set.range (segmentSocleMonomial T hX))
  let ι := inclusion.{u,v} T n
  let b := GeneralLinear.realizeIrreducibles.{v,u} n K.Carrier
  obtain ⟨r, hw, hm⟩ := hTriangular K T n hn
  change ι (b (generator c)) ∈ S
  induction c using hw.induction with
  | h c ih =>
    obtain ⟨d, _, hd, hL, hone, hlower⟩ := hm c
    let x := ofRepresentation d.induced hL
    let y := b (generator c)
    have hx : ι x ∈ S := orderedProduct_class_mem_monomialSpan T hn hX d hd hL
    have hy : factorMap y = generator c := LinearMap.congr_fun factorMap_comp_realize (generator c)
    have hxy : ι (x - y) ∈ S := by
      apply inclusion_mem_of_constituents T S
      intro c' hc'
      have hc' := Finsupp.mem_support_iff.mp hc'
      rw [map_sub, Finsupp.sub_apply, hy] at hc'
      by_cases he : c' = c
      · subst c'
        change factorMap x c = 1 at hone
        exact False.elim (hc' (by rw [hone]; simp [generator]))
      · have h0 : generator c c' = 0 := Finsupp.single_eq_of_ne he
        exact ih c' (hlower c' he (by simpa only [h0, sub_zero] using hc'))
    rw [map_sub] at hxy
    exact (S.sub_mem_iff_right (x := ι x) (y := ι y) hx).mp hxy

/-- The segment induction monomials span the full graded exact group
under the triangular constituent theorem. -/
theorem localFieldSegmentMonomialSpanning_of_triangularity
    (hTriangular : LocalFieldSegmentMonomialTriangularityStatement.{u,v}) :
    LocalFieldSegmentMonomialSpanningStatement.{u,v} := by
  classical
  intro K T hX
  let := T.topology
  let S := Submodule.span ℤ (Set.range (segmentSocleMonomial T hX))
  change S = ⊤
  have hu : unit T ∈ S := Submodule.subset_span ⟨[], rfl⟩
  apply top_unique
  intro x _
  rw [← DirectSum.sum_support_of x]
  refine S.sum_mem fun n _ => ?_
  change inclusion T n (x n) ∈ S
  rcases Nat.eq_zero_or_pos n with h | hn
  · subst n
    obtain ⟨k, hk⟩ := inclusion_zero_eq_smul T (x 0)
    rw [← hk]
    exact S.smul_mem k hu
  · exact inclusion_mem_of_constituents T S _ fun c _ =>
      positive_basis_mem_monomialSpan T hX hTriangular hn c

/-- Over every local field, for every binary induction exactness and
finite-length witness, the segment induction monomials span the graded exact
Grothendieck group over `ℤ`. -/
theorem localFieldSegmentMonomialSpanning :
    LocalFieldSegmentMonomialSpanningStatement.{u,v} :=
  localFieldSegmentMonomialSpanning_of_triangularity
    localFieldSegmentMonomialTriangularity.{u,v}

end Langlands.Aubert.LocalFieldGraded
