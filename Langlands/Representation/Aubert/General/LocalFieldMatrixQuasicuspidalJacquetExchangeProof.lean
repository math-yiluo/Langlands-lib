import Langlands.Representation.Aubert.General.LocalFieldMatrixQuasicuspidalJacquetExchangeStatement
import Langlands.Representation.Aubert.General.LocalFieldMatrixJacquetRegrouping
import Langlands.Representation.Aubert.QuasicuspidalEigenvalue
import Langlands.AllField.Representation.CuspidalSupport.AssociatedGeometricPiecesEquivalenceProof
import Langlands.Representation.Geometric.LeadingOppositeFiltration
import Langlands.Representation.Geometric.OuterReversalInduction

/-! The whole reversed Jacquet refinement survives on a quasicuspidal class. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

namespace Langlands.Aubert.General.RationalPointFamily.GL

open GeneralLinear Geometric CuspidalSupport Parabolic SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup
open CuspidalSupport.MinimalRefinedJacquet (wholeRefinement)

universe u v

variable {F : Type u} [Field F] (T : LocalFieldData F) {n : ℕ}
  (h : LocalFieldMatrixParabolicExactLength.{u,v} T n) (C : BlockShape n)

/-- For a proper target refinement `Q`, the reversal term vanishes on a class
whose normalized Jacquet module along `C.reverse` is quasicuspidal: its source
shape flattens the outer reversal of `Q`, which is proper, so restriction in
stages passes through a zero refined Jacquet module. -/
private theorem reversalTerm_eq_zero (Q : BlockRefinement C) (hQ : Q ≠ wholeRefinement C)
    (hR : ∀ B : BlockShape n, LocalFieldMatrixRefinementExactLength.{u,v} T B) :
    letI := T.topology
    ∀ (A : SmoothRep.{0,u,max (u + 1) v} ℂ (GeneralLinear n F)) (hA : A.HasFiniteLength),
      let J := (T.normalizedJacquetFunctor C.reverse).obj A
      IsLeviQuasicuspidal C.reverse J.representation →
      localFieldCanonicalJacquetGeometricTerm T h C Q C.reversePermutation (hR C)
        (ofRepresentation A hA) = 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A hA J hqc
  let S := outerReverseRefinement C Q
  have hS : refinedParabolic F C.reverse S ≠ ⊤ := by
    intro ht
    apply hQ
    apply eq_wholeRefinement_of_refinedParabolic_eq_top (R := F)
    apply top_unique
    intro m _
    exact (outerReverseLeviEquiv_mem_refinedParabolic_iff C F Q m).mp (by rw [ht]; trivial)
  let X := (T.normalizedRefinedJacquetFunctor C.reverse S).obj J
  let hJ := (h C.reverse).2.2.1 A hA
  let hX := (hR C.reverse S).2.2.1 J hJ
  let : Subsingleton X.obj := hqc S hS
  have hzero : ofRepresentation X hX = 0 :=
    IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton X hX
  let x := ofRepresentation A hA
  let r (B : BlockShape n) := map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2
  let rS := map (T.normalizedRefinedJacquetFunctor C.reverse S)
    (hR C.reverse S).2.2.1 (hR C.reverse S).2.2.2
  have hFlat : r (C.reverse.flatten S) x = 0 := by
    have he := LinearMap.congr_fun
      (localFieldIteratedJacquetMap_eq_flattened T C.reverse S h (hR C.reverse)) x
    change (flattenedLeviK0.{u,max (u + 1) v} F C.reverse S)
      (rS (r C.reverse x)) = r (C.reverse.flatten S) x at he
    rw [← he]
    simp only [rS, r, x, map_ofRepresentation]
    rw [show ofRepresentation X _ = 0 from hzero, map_zero]
  let hw := conjugatesLevi_outerReverseFlattened C Q F
  rw [localFieldCanonicalJacquetGeometricTerm_eq T h _ C Q C.reversePermutation hw (hR C)]
  simp only [localFieldJacquetGeometricTerm, LinearMap.comp_apply]
  exact (by rw [show map _ _ _ x = 0 from hFlat]; simp)

/-- For the whole target refinement, the reversal term is the class of the
Levi transport of the normalized Jacquet module along `C.reverse`: the
geometric piece of the block reversal has whole intersections and is that
transport. -/
private theorem reversalTerm_whole (hn : 0 < n)
    (hR : ∀ B : BlockShape n, LocalFieldMatrixRefinementExactLength.{u,v} T B) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (A : SmoothRep.{0,u,max (u + 1) v} ℂ (GeneralLinear n F)) (hA : A.HasFiniteLength),
      let J := (T.normalizedJacquetFunctor C.reverse).obj A
      IsLeviQuasicuspidal C.reverse J.representation →
      let hw := conjugatesLevi_reversePermutation F C
      let X := (transportFunctor C.reverse C C.reversePermutation hw).obj J
      let hX := transportFunctor_preservesFiniteLength F C.reverse C C.reversePermutation hw J
        ((h C.reverse).2.2.1 A hA)
      localFieldCanonicalJacquetGeometricTerm T h C (wholeRefinement C) C.reversePermutation (hR C)
        (ofRepresentation A hA) = ofRepresentation X hX := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A hA J hqc hw X hX
  let B := C.reverse
  let w : MinimalRepresentatives B C :=
    ⟨C.reversePermutation, ⟨(inverseReversalMinimal C).property.2,
      (inverseReversalMinimal C).property.1⟩⟩
  obtain ⟨S, R, hS, hR', _m, _e, _⟩ :=
    localFieldMatrixGeometricGrothendieck.{u,v} F T n hn B C
  let P := AllField.CuspidalSupport.geometricPieceSmoothFunctor F T B C w.val (S w) (R w)
    (hS w).2.1 (hR' w).2.1
  have hw' : ConjugatesLevi (F := F) B C w.val := hw
  have hfull : refinedLevi F C (R w) = ⊤ :=
    (hR' w).2.1.symm.trans (targetLevi_eq_top_of_conjugates B C w.val hw')
  have hWhole : R w = wholeRefinement C :=
    eq_wholeRefinement_of_refinedParabolic_eq_top (R := F) C (R w)
      (refinedParabolic_eq_top_of_refinedLevi_eq_top C (R w) hfull)
  obtain ⟨e⟩ := (AllField.CuspidalSupport.associatedGeometricPieceEquivalence.{u,max (u + 1) v}
    F T n) B C J hqc ⟨⟨w.val, hw'⟩⟩ w (S w) (R w) (hS w) (hR' w) hw'
  let e' : P.obj J ≅ X := SmoothRep.mkIso e
  have hP := hasFiniteLength_of_iso e'.symm hX
  have hClass := localFieldFlattenedGeometricTerm_apply T h B C w.val (S w) (R w)
    (hS w).2.1 (hR' w).2.1 (hR B) (hR C) A hA hP
  change ofRepresentation (P.obj J) hP =
    localFieldCanonicalJacquetGeometricTerm T h C (R w) C.reversePermutation (hR C)
      (ofRepresentation A hA) at hClass
  rw [hWhole] at hClass
  exact hClass.symm.trans (ofObject_eq_of_iso e')

/-- Positive-rank reverse Jacquet exchange on a quasicuspidal reversed object. -/
theorem localFieldMatrixQuasicuspidalJacquetExchange :
    LocalFieldMatrixQuasicuspidalJacquetExchangeStatement.{u,v} := by
  classical
  intro F _ T n hn h C
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let _ : Fintype (BlockRefinement C) := Fintype.ofFinite _
  intro A hA J hqc hw X hX
  let hR := localFieldRefinedParabolicPreservation.{u,v} F T n
  let x := ofRepresentation A hA
  have he := LinearMap.congr_fun (localFieldMatrixJacquet_reversalSum T h hn C hR) x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] at he
  change _ = (-1 : ℤ) ^ (n - C.length) • ofRepresentation X hX
  rw [he, Finset.sum_eq_single (wholeRefinement C)]
  · rw [refinementSignExponent_wholeRefinement C,
      reversalTerm_whole T h C hn hR A hA hqc]
  · intro Q _ hQ
    rw [reversalTerm_eq_zero T h C Q hQ hR A hA hqc, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Langlands.Aubert.General.RationalPointFamily.GL
