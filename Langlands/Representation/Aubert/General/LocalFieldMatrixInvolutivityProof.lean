import Langlands.Representation.Aubert.General.LocalFieldMatrixInvolutivityStatement
import Langlands.Representation.Aubert.General.LocalFieldMatrixInductionCommutationProof
import Langlands.Representation.Parabolic.LocalFieldFlattenedJacquetEquivalenceProof
import Langlands.Representation.Aubert.RefinementCancellation
import Langlands.AllField.Representation.Induction.SingleBlockSupplement

/-! # Involutivity of the unadjusted matrix Aubert operator over a local field

Aubert's Theorem 1.7(3) for the standard block-shape model of `GL_n(F)`. In
positive rank the square is expanded with induction commutation, the nested
induction–Jacquet terms are moved to the flattened shape by transitivity of
normalized induction and of normalized Jacquet restriction, the resulting
alternating sum over refinements cancels to the shape with no cuts, and the
one-block term is the identity. Rank zero is the identity directly. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Aubert.General.RationalPointFamily.GL

open GeneralLinear Geometric SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

variable {F : Type u} [Field F] (T : LocalFieldData F) {n : ℕ}

/-- Normalized Jacquet restriction along the flattened shape is isomorphic to
restriction in stages, pulled back along the flattened Levi equivalence. -/
private theorem flattenedJacquetIso (B : BlockShape n) (S : BlockRefinement B) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ A : SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear n F),
      Nonempty ((T.normalizedJacquetFunctor (B.flatten S)).obj A ≅
        SmoothRep.pullback (flattenedLeviEquivContinuous F B S)
          ((T.normalizedRefinedJacquetFunctor B S).obj ((T.normalizedJacquetFunctor B).obj A))) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A
  exact ⟨SmoothRep.mkIso
    (AllField.Parabolic.localFieldFlattenedJacquetEquivalence F T n B S A A.representation).some.val⟩

/-- Restricting in stages and transporting to flattened coordinates gives the
exact class map for ordinary restriction along the flattened parabolic. -/
theorem localFieldIteratedJacquetMap_eq_flattened (B : BlockShape n) (S : BlockRefinement B)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hR : LocalFieldMatrixRefinementExactLength.{u, v} T B) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    let r (C : BlockShape n) := map (T.normalizedJacquetFunctor C) (h C).2.2.1 (h C).2.2.2
    let rR := map (T.normalizedRefinedJacquetFunctor B S) (hR S).2.2.1 (hR S).2.2.2
    (flattenedLeviK0.{u, max (u + 1) v} F B S).toLinearMap.comp (rR.comp (r B)) =
      r (B.flatten S) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro r rR
  apply hom_ext_object ℂ (GeneralLinear n F)
  intro A
  let Q := (T.normalizedRefinedJacquetFunctor B S).obj ((T.normalizedJacquetFunctor B).obj A.val)
  let J := (T.normalizedJacquetFunctor (B.flatten S)).obj A.val
  let V := SmoothRep.pullback (flattenedLeviEquivContinuous F B S) Q
  have hQ : Q.HasFiniteLength := (hR S).2.2.1 _ ((h B).2.2.1 A.val A.property)
  have hV : V.HasFiniteLength :=
    pullbackFunctor_preservesFiniteLength (flattenedLeviEquivContinuous F B S) Q hQ
  have hJ : J.HasFiniteLength := (h (B.flatten S)).2.2.1 A.val A.property
  let c := flattenedLeviK0.{u, max (u + 1) v} F B S
  let x := ofRepresentation A.val A.property
  change c (rR (r B x)) = r (B.flatten S) x
  simp only [x, r, rR, map_ofRepresentation]
  have hClass : c (ofRepresentation Q hQ) = ofRepresentation V hV :=
    flattenedLeviK0_finiteLengthClass.{u, max (u + 1) v} F B S Q hQ hV
  obtain ⟨e⟩ := flattenedJacquetIso.{u, v} T B S A.val
  exact hClass.trans (ofObject_eq_of_iso (A := ⟨V, hV⟩) (B := ⟨J, hJ⟩) e.symm)

/-- A nested induction–Jacquet term of a refinement is the induction–Jacquet term
of the flattened shape. -/
private theorem nestedInductionJacquet_apply (B : BlockShape n) (S : BlockRefinement B)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hR : LocalFieldMatrixRefinementExactLength.{u, v} T B) :
    letI := T.topology
    let i (C : BlockShape n) := map (T.normalizedParabolicInductionFunctor C) (h C).1 (h C).2.1
    let r (C : BlockShape n) := map (T.normalizedJacquetFunctor C) (h C).2.2.1 (h C).2.2.2
    let iR := map (T.normalizedRefinedInductionFunctor B S) (hR S).1 (hR S).2.1
    let rR := map (T.normalizedRefinedJacquetFunctor B S) (hR S).2.2.1 (hR S).2.2.2
    ∀ x, i B (iR (rR (r B x))) = i (B.flatten S) (r (B.flatten S) x) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro i r iR rR x
  let c := flattenedLeviK0.{u, max (u + 1) v} F B S
  calc
    _ = i (B.flatten S) (c (rR (r B x))) :=
      LinearMap.congr_fun (localFieldIteratedInductionMap_eq_flattened.{u, v} T B S h hR) (rR (r B x))
    _ = _ := congrArg (i (B.flatten S))
      (LinearMap.congr_fun (localFieldIteratedJacquetMap_eq_flattened.{u, v} T B S h hR) x)

/-- For a shape with one block, normalized induction of the normalized Jacquet
module is isomorphic to the original representation. -/
private theorem oneBlockInductionJacquetIso (B : BlockShape n) (hB : B.length = 1) :
    letI := T.topology
    ∀ A : SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear n F),
      Nonempty ((T.normalizedParabolicInductionFunctor B).obj
        ((T.normalizedJacquetFunctor B).obj A) ≅ A) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro A
  let ρ := A.representation
  let J := (T.normalizedJacquetFunctor B).obj A
  let f := AllField.FiniteLengthAssembly.singleBlockJacquetInclusion T B hB ρ
  let e := f.ofBijective
    ⟨AllField.FiniteLengthAssembly.singleBlockJacquetInclusion_injective T B hB ρ,
      B.jacquetMk_surjective ρ⟩
  let p := B.singleBlockLeviEquiv hB F
  have hp (g : GeneralLinear n F) : B.leviEmbedding F (p.symm g) = g := p.apply_symm_apply g
  let eJ : Representation.Equiv (J.representation.comp p.symm.toMonoidHom) ρ :=
    Representation.Equiv.mk e.symm.toLinearEquiv (fun g => by
      change e.symm.toLinearEquiv.toLinearMap ∘ₗ T.normalizedJacquet B ρ (p.symm g) =
        ρ g ∘ₗ e.symm.toLinearEquiv.toLinearMap
      simpa only [MonoidHom.comp_apply, hp g] using e.symm.isIntertwining' (p.symm g))
  let eI := T.singleBlockNormalizedInducedEquiv B hB J.representation J.isSmooth
  exact ⟨SmoothRep.mkIso (eI.trans eJ)⟩

/-- The exact class map of the one-block induction–Jacquet term is the identity. -/
private theorem matrixWholeTerm (B : BlockShape n) (hB : B.length = 1)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n) :
    letI := T.topology
    (map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1).comp
      (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2) = LinearMap.id := by
  let := T.topology
  apply hom_ext_object ℂ (GeneralLinear n F)
  intro A
  let x := ofRepresentation A.val A.property
  change map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1
    (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2 x) = x
  simp only [x, map_ofRepresentation]
  obtain ⟨e⟩ := oneBlockInductionJacquetIso.{u, v} T B hB A.val
  exact ofObject_eq_of_iso e

/-- In positive rank the square of the operator is the identity, for any witness. -/
private theorem matrixInvolutivity_positive (hn : 0 < n)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n) :
    letI := T.topology
    let D := localFieldMatrixAlternatingOperator T n h
    D.comp D = LinearMap.id := by
  let := T.topology
  classical
  let _ : Fintype (BlockShape n) := Fintype.ofFinite _
  let _ (B : BlockShape n) : Fintype (BlockRefinement B) := Fintype.ofFinite _
  intro D
  choose h' hR hComm using fun B : BlockShape n => localFieldMatrixInductionCommutation.{u, v} F T n B
  apply LinearMap.ext
  intro x
  let i (B : BlockShape n) := map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1
  let r (B : BlockShape n) := map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2
  let f (B : BlockShape n) := i B (r B x)
  have hD : D x = ∑ B : BlockShape n, (-1 : ℤ) ^ (n - B.length) • f B := by
    simp only [D, localFieldMatrixAlternatingOperator, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, i, r, f]
  have hc (B : BlockShape n) (y : B.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} F) :
      D (i B y) = i B (localFieldMatrixRefinedAlternatingOperator T B (hR B) y) :=
    LinearMap.congr_fun (hComm B) y
  change D (D x) = x
  calc
    _ = ∑ B : BlockShape n, (-1 : ℤ) ^ (n - B.length) • D (f B) := by
      rw [hD, map_sum]
      simp only [map_smul]
    _ = ∑ B : BlockShape n, (-1 : ℤ) ^ (n - B.length) •
        i B (localFieldMatrixRefinedAlternatingOperator T B (hR B) (r B x)) := by
      simp only [f, hc]
    _ = refinementAlternatingSum f := by
      change _ = ∑ B : BlockShape n, ∑ S : BlockRefinement B,
        ((-1 : ℤ) ^ (n - B.length) * (-1 : ℤ) ^ (n - (B.flatten S).length)) • f (B.flatten S)
      apply Finset.sum_congr rfl
      intro B _
      unfold localFieldMatrixRefinedAlternatingOperator
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [map_smul, smul_smul, refinementSignExponent_eq]
      congr 1
      exact nestedInductionJacquet_apply.{u, v} T B S h (hR B) x
    _ = f ((BlockShape.cutEquiv n).symm ∅) := refinementAlternatingSum_eq f
    _ = x := by
      let B := (BlockShape.cutEquiv n).symm ∅
      have hcuts : B.cuts = ∅ := BlockShape.cuts_cutEquiv_symm _
      have hc := B.cuts_card
      rw [hcuts, Finset.card_empty] at hc
      have hp := B.toComposition.length_pos_iff.mpr hn
      have hl : B.toComposition.length = B.length := by
        simp only [BlockShape.toComposition, Composition.length, List.length_ofFn]
      exact LinearMap.congr_fun (matrixWholeTerm.{u, v} T B (by omega) h) x

/-- The actual unadjusted matrix Aubert operator is involutive in all ranks. -/
theorem localFieldMatrixInvolutivity : LocalFieldMatrixInvolutivityStatement.{u, v} := by
  intro F _ T n
  let := T.topology
  have h := localFieldMatrixParabolicPreservation.{u, v} F T n
  refine ⟨h, ?_⟩
  cases n with
  | zero => simp only [localFieldMatrixAlternatingOperator_rankZero, LinearMap.id_comp]
  | succ n => exact matrixInvolutivity_positive.{u, v} T (Nat.succ_pos n) h

end Langlands.Aubert.General.RationalPointFamily.GL
