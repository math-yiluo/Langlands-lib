import Langlands.Endoscopy.CoTempered.RectangleHom
import Langlands.Endoscopy.CoTempered.RectangleQuotients
import Langlands.Endoscopy.CoTempered.RectangleSwap
import Langlands.Endoscopy.CoTempered.RectangleTensor
import Langlands.Representation.Classification.SegmentJacquetReversal
import Langlands.Representation.Classification.SegmentFullJacquetEdges
import Langlands.Representation.Smooth.Schur.Proof

/-! # Spanning quotient maps from uniform products of twists -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords

open GeneralLinear Langlands.Classification PadicField.TopologicalData
  CuspidalJacquetMultiplicity OppositeCuspidalJacquetFiltration

universe u v w z

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {r m : ℕ} (hr : 0 < r)
  (A : letI := T.topology; SupercuspidalRep.{u,v} (F := F.Carrier) (n := r))
  (x : Fin m → ℕ)

/-- Pullback along block reversal reverses an arbitrary word of twists. -/
def tensorReverseEquiv :
    let B := BlockShape.uniform m r hr
    Representation.Equiv
      ((tensor T hr A x).ρ.comp (leviReverseEquiv B).toMonoidHom)
      (tensor T hr A (fun i => x i.rev)).ρ := by
  letI := T.topology
  let B := BlockShape.uniform m r hr
  let σ : Fin m → Representation ℂ (GeneralLinear r F.Carrier) A.obj :=
    fun i => (T.segmentFactor A.obj (x i : ℝ)).representation
  let e := FiniteTensor.reindexEquiv Fin.revPerm σ
  have hrev (g : B.Levi F.Carrier) :
      leviReverseEquiv B g =
        (FiniteTensor.reindexGroup
          (fun _ : Fin m => GeneralLinear r F.Carrier) Fin.revPerm).symm g := by
    funext i
    change g i.rev = _
    have hi := (FiniteTensor.reindexGroup_symm_apply_image
      (fun _ : Fin m => GeneralLinear r F.Carrier) Fin.revPerm g i.rev).symm
    change g i.rev =
      (FiniteTensor.reindexGroup
        (fun _ : Fin m => GeneralLinear r F.Carrier) Fin.revPerm).symm g i.rev.rev at hi
    simpa only [Fin.rev_rev] using hi
  refine Representation.Equiv.mk e.toLinearEquiv (fun g => ?_)
  change e.toLinearEquiv.toLinearMap.comp
      ((FiniteTensor.external σ) (leviReverseEquiv B g)) =
    (FiniteTensor.external (fun i => σ i.rev) g).comp e.toLinearEquiv.toLinearMap
  rw [hrev]
  exact e.isIntertwining' g

set_option maxHeartbeats 900000 in
/-- Transport the upper count along block reversal. -/
theorem upper_iff_opposite_reverse (P : Rep.{w} ℂ (GeneralLinear (m * r) F.Carrier))
    (k : ℕ) :
    let B := BlockShape.uniform m r hr
    HasJordanHolderMultiplicity (upperJacquet T B P) (tensor T hr A x) k ↔
      HasJordanHolderMultiplicity (oppositeJacquet T B P) (tensor T hr A (fun i => x i.rev)) k := by
  let B := BlockShape.uniform m r hr
  let σ := tensor T hr A x
  let τ := tensor T hr A (fun i => x i.rev)
  have h := groupEquivJordanHolderMultiplicityTransport ℂ
    (B.reverse.Levi F.Carrier) (B.Levi F.Carrier)
    (leviReverseEquiv B) (upperJacquet T B.reverse P) σ k
  have ht := equivJordanHolderMultiplicityTransport ℂ (B.Levi F.Carrier)
    (Rep.of ((T.normalizedJacquet B.reverse P.ρ).comp (leviReverseEquiv B).toMonoidHom))
    (oppositeJacquet T B P)
    (Rep.of (σ.ρ.comp (leviReverseEquiv B).toMonoidHom)) τ
    (oppositeJacquetReverseEquiv T B P) (tensorReverseEquiv T hr A x) k
  exact h.trans ht

/-- Upper multiplicity for the reversed word is opposite multiplicity
for the original word. -/
theorem upper_reverse_iff_opposite (P : Rep.{w} ℂ (GeneralLinear (m * r) F.Carrier))
    (k : ℕ) :
    let B := BlockShape.uniform m r hr
    HasJordanHolderMultiplicity (upperJacquet T B P) (tensor T hr A (fun i => x i.rev)) k ↔
      HasJordanHolderMultiplicity (oppositeJacquet T B P) (tensor T hr A x) k := by
  have h := upper_iff_opposite_reverse T hr A (fun i => x i.rev) P k
  simpa only [Fin.rev_rev] using h

/-- The uniform product is admissible, as is its inducing tensor. -/
theorem product_admissible :
    letI := T.topology
    IsAdmissible (tensor T hr A x).ρ ∧
      IsAdmissible (product T hr A x).representation := by
  let := T.topology
  have h : IsAdmissible (tensor T hr A x).ρ :=
    FiniteTensor.isAdmissible_external
      (fun i => (T.segmentFactor A.obj (x i : ℝ)).representation)
      (fun i => (segmentSupercuspidalFactor F T A (x i : ℝ)).property.2.1)
  exact ⟨h, Parabolic.normalizedInductionAdmissibility F T
    (BlockShape.uniform m r hr) _ _ h⟩

set_option maxHeartbeats 1200000 in
/-- A surjection from a product spans the intertwining space as soon as the
tensor of the reversed word occurs at most once in the upper Jacquet module. -/
theorem spanning_of_upper_count (hm : 0 < m)
    (P : letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear (m * r) F.Carrier))
    (q : letI := T.topology; (product T hr A x).representation.IntertwiningMap P.representation)
    (hq : Function.Surjective q)
    (hc : ∃ k, HasJordanHolderMultiplicity
      (upperJacquet T (BlockShape.uniform m r hr) P.obj)
      (tensor T hr A (fun i => x i.rev)) k ∧ k ≤ 1) :
    letI := T.topology
    SpanningQuotient (product T hr A x) P := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (m * r)
  refine ⟨q, hq, ?_⟩
  intro f
  by_cases hq0 : q = 0
  · refine ⟨0, ?_⟩
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    obtain ⟨u, hu⟩ := hq (f v)
    rw [hq0] at hu
    rw [zero_smul]
    exact hu.symm
  let B := BlockShape.uniform m r hr
  obtain ⟨hσ, hI⟩ := product_admissible T hr A x
  have hP : IsAdmissible P.representation := by
    refine Unramified.SphericalExistence.isAdmissible_of_surjective ?_ q hq hI
    intro H
    obtain ⟨K, hK, hKH, -⟩ := B.exists_compactOpenSubgroup_hasBlockIwahoriFactorization T
      (H.isOpen.mem_nhds H.one_mem)
    exact ⟨K, hK, hKH⟩
  have hi := tensor_irreducible T hr hm A x
  obtain ⟨k, hk, hk₁⟩ := hc
  have ho := (upper_reverse_iff_opposite T hr A x P.obj k).mp hk
  obtain ⟨E, -, -⟩ := Parabolic.normalizedSecondAdjointness.{u,v,max u v}.1 p F T
    (m * r) (Nat.mul_pos hm hr) B
  refine RectangleHom.of_adjoint (A := (product T hr A x).obj) (B := P.obj)
    (E (tensor T hr A x) P.obj hσ hP) hi ?_ ho hk₁ q hq0 f
  intro g
  obtain ⟨c, h, -⟩ := admissibleSchur_scalarEndomorphism _ hσ hi g
  exact ⟨c, fun y => by rw [h]; rfl⟩

set_option maxHeartbeats 700000 in
/-- The same criterion can be checked on any smooth representation
surjecting onto the target. -/
theorem spanning_of_quotient (hm : 0 < m)
    (P : letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear (m * r) F.Carrier))
    (Q : letI := T.topology; SmoothRep.{0,u,z} ℂ (GeneralLinear (m * r) F.Carrier))
    (q : letI := T.topology; (product T hr A x).representation.IntertwiningMap P.representation)
    (hq : Function.Surjective q)
    (g : letI := T.topology; Q.representation.IntertwiningMap P.representation)
    (hg : Function.Surjective g)
    (hc : ∃ k, HasJordanHolderMultiplicity
      (upperJacquet T (BlockShape.uniform m r hr) Q.obj)
      (tensor T hr A (fun i => x i.rev)) k ∧ k ≤ 1) :
    letI := T.topology
    SpanningQuotient (product T hr A x) P := by
  let := T.topology
  refine spanning_of_upper_count T hr A x hm P q hq ?_
  let B := BlockShape.uniform m r hr
  obtain ⟨k, hk, hk₁⟩ := hc
  obtain ⟨l, hl, hlk⟩ := HeadDetectingCount.exists_count_le_of_surjective
    (B := upperJacquet T B Q.obj) (C := upperJacquet T B P.obj)
    (tensor T hr A (fun i => x i.rev)) (T.normalizedJacquetMap B g)
    (SegmentFullJacquet.normalizedJacquetMap_surjective F T B g Q.isSmooth hg) hk
  exact ⟨l, hl, hlk.trans hk₁⟩

end Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords
