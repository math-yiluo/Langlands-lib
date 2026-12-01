import Langlands.Representation.Aubert.General.LocalFieldMatrixQuasicuspidalCutClassStatement
import Langlands.Representation.Aubert.General.LocalFieldMatrixInductionCommutationProof
import Langlands.AllField.Representation.CuspidalSupport.AssociatedGeometricPiecesEquivalenceProof
import Langlands.AllField.Representation.CuspidalSupport.JacquetSubquotientProof
import Langlands.AllField.Group.GL.CompactOpenSupplement
import Langlands.Representation.Induction.SurjectivityProof
import Langlands.Representation.Smooth.ConstituentSupport

/-! The actual geometric filtration on a quasicuspidal induction. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical

namespace Langlands.Aubert.General.RationalPointFamily.GL

open GeneralLinear Geometric CuspidalSupport SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

variable {F : Type u} [Field F] (T : LocalFieldData F) {n : ℕ}

private theorem fullRefinementInductionJacquetIso (B : BlockShape n) (S : BlockRefinement B)
    (hS : refinedParabolic F B S = ⊤) :
    letI := T.topology
    ∀ A : SmoothRep.{0, u, max (u + 1) v} ℂ (B.Levi F),
      Nonempty ((T.normalizedRefinedInductionFunctor B S).obj
        ((T.normalizedRefinedJacquetFunctor B S).obj A) ≅ A) := by
  let := T.topology
  intro A
  let J := (T.normalizedRefinedJacquetFunctor B S).obj A
  have hL : refinedLevi F B S = ⊤ := refinedLevi_eq_top_of_refinedParabolic_eq_top B S hS
  let e := AllField.CuspidalSupport.fullRefinedJacquetEquiv T B S hL A.representation
  exact ⟨SmoothRep.mkIso (AllField.CuspidalSupport.fullRefinedInductionEquiv
    T B S hL J.representation A.representation e A.isSmooth)⟩

private theorem refinedTerm_quasicuspidal (B : BlockShape n) (S : BlockRefinement B)
    (hR : LocalFieldMatrixRefinementExactLength.{u, v} T B) :
    letI := T.topology
    let i := map (T.normalizedRefinedInductionFunctor B S) (hR S).1 (hR S).2.1
    let r := map (T.normalizedRefinedJacquetFunctor B S) (hR S).2.2.1 (hR S).2.2.2
    ∀ (A : SmoothRep.{0, u, max (u + 1) v} ℂ (B.Levi F)) (hA : A.HasFiniteLength),
      IsLeviQuasicuspidal B A.representation →
      let x := ofRepresentation A hA
      i (r x) = (if refinedParabolic F B S = ⊤ then 1 else 0 : ℕ) • x := by
  let := T.topology
  intro i r A hA hqc x
  let J := (T.normalizedRefinedJacquetFunctor B S).obj A
  have hJ : J.HasFiniteLength := (hR S).2.2.1 A hA
  by_cases hS : refinedParabolic F B S = ⊤
  · simp only [ite_eq_left hS, one_nsmul, i, r, x, map_ofRepresentation]
    obtain ⟨e⟩ := fullRefinementInductionJacquetIso.{u, v} T B S hS A
    exact ofObject_eq_of_iso e
  · have : Subsingleton J.obj := hqc S hS
    have hzero : r x = 0 :=
      (map_ofRepresentation _ _ _ A hA).trans
        (IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton J hJ)
    rw [hzero, map_zero, ite_eq_right hS, zero_nsmul]

/-- Every induced geometric piece has either zero class or the original
induced class, according to the source refinement of the quasicuspidal object. -/
private theorem inducedPiece_quasicuspidal (B C : BlockShape n)
    (w : Equiv.Perm (Fin n)) (S : BlockRefinement B) (R : BlockRefinement C)
    (hS : sourceLevi F B C w = refinedLevi F B S)
    (hR : sourceLevi F C B w⁻¹ = refinedLevi F C R)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hb : LocalFieldMatrixRefinementExactLength.{u, v} T B)
    (hc : LocalFieldMatrixRefinementExactLength.{u, v} T C) :
    letI := T.topology
    let i (D : BlockShape n) := map (T.normalizedParabolicInductionFunctor D) (h D).1 (h D).2.1
    let P := AllField.CuspidalSupport.geometricPieceSmoothFunctor F T B C w S R hS hR
    ∀ (A : SmoothRep.{0, u, max (u + 1) v} ℂ (B.Levi F)) (hA : A.HasFiniteLength)
      (hP : (P.obj A).HasFiniteLength),
      IsLeviQuasicuspidal B A.representation →
      i C (ofRepresentation (P.obj A) hP) =
        (if refinedParabolic F B S = ⊤ then 1 else 0 : ℕ) • i B (ofRepresentation A hA) := by
  let := T.topology
  intro i P A hA hP hqc
  let x := ofRepresentation A hA
  let r := map (T.normalizedRefinedJacquetFunctor B S) (hb S).2.2.1 (hb S).2.2.2
  let j := map (T.normalizedRefinedInductionFunctor B S) (hb S).1 (hb S).2.1
  have hPiece := localFieldGeometricPieceClass_eq_refined.{u, v}
    T B C w S R hS hR hb hc A hA hP
  have hTransport := localFieldTransportedInductionClass_eq_source.{u, v}
    T B C w S R hS hR h hb hc (r x)
  calc
    _ = i B (j (r x)) := (congrArg (i C) hPiece).trans hTransport
    _ = _ := by
      rw [refinedTerm_quasicuspidal.{u, v} T B S hb A hA hqc, map_nsmul]

/-- The actual normalized cut term on a quasicuspidal induction has class
a natural multiple of the original induced class. -/
theorem localFieldMatrixQuasicuspidalCutClass :
    LocalFieldMatrixQuasicuspidalCutClassStatement.{u, v} := by
  intro F _ T n hn B C
  let := T.topology
  let h := localFieldMatrixParabolicPreservation.{u, v} F T n
  let hb : LocalFieldMatrixRefinementExactLength.{u, v} T B :=
    fun S => localFieldRefinedParabolicPreservation F T n B S
  let hc : LocalFieldMatrixRefinementExactLength.{u, v} T C :=
    fun S => localFieldRefinedParabolicPreservation F T n C S
  refine ⟨h, ?_⟩
  intro i r A hA hqc x
  obtain ⟨S, R, hS, hR, m, e, hG⟩ := localFieldMatrixGeometricGrothendieck.{u, v} F T n hn B C
  obtain ⟨hJ, hP, hClass⟩ := hG A hA
  let f (j : Fin m) : ℕ := if refinedParabolic F B (S (e j)) = ⊤ then 1 else 0
  refine ⟨∑ j, f j, ?_⟩
  have hEval : r x = ofRepresentation ((T.normalizedJacquetFunctor C).obj
      ((T.normalizedParabolicInductionFunctor B).obj A)) hJ := by
    simp only [r, x, i, map_ofRepresentation]
  simp only [CategoryTheory.Functor.comp_obj] at hClass
  rw [hEval, hClass, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  exact inducedPiece_quasicuspidal.{u, v} T B C (e j).val (S (e j)) (R (e j))
    (hS (e j)).2.1 (hR (e j)).2.1 h hb hc A hA (hP j) hqc

private theorem normalizedInduction_subquotient (C : BlockShape n) :
    letI := T.topology
    ∀ {A D : SmoothRep.{0, u, v} ℂ (C.Levi F)}, IsSubquotient D A →
      IsSubquotient ((T.normalizedParabolicInductionFunctor C).obj D)
        ((T.normalizedParabolicInductionFunctor C).obj A) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearTopologicalGroup n
  let := T.generalLinearT2Space n
  intro A D hD
  obtain ⟨X, j, q, hj, hq⟩ := isSubquotient_iff_exists.mp hD
  let I := T.normalizedParabolicInductionFunctor C
  refine isSubquotient_iff_exists.mpr ⟨I.obj X, I.map j, I.map q, ?_, ?_⟩
  · exact T.normalizedParabolicInducedMap_injective C (hom j) hj
  · change Function.Surjective (T.normalizedParabolicInducedMap C (hom q))
    let χ := C.inflateCharacter (T.leviHalfCharacter C)
    apply Induction.smoothInductionSurjectivity (GeneralLinear n F)
    · intro K
      let L := T.generalLinearCompactOpen n K (K.isOpen.mem_nhds K.one_mem)
      exact ⟨L.1, L.2.1, L.2.2⟩
    · exact C.isClosed_parabolic F
    · exact (isSmooth_twist_iff χ.toMonoidHom _ χ.isOpen_ker).mpr
        (isSmooth_comp (C.leviProjection F) (C.leviProjectionContinuous F).continuous X.isSmooth)
    · exact (isSmooth_twist_iff χ.toMonoidHom _ χ.isOpen_ker).mpr
        (isSmooth_comp (C.leviProjection F) (C.leviProjectionContinuous F).continuous D.isSmooth)
    · exact hq

/-- Each actual cut term of a subquotient of a quasicuspidal induction has
irreducible constituent support in the original induction. -/
theorem localFieldMatrixQuasicuspidalCutConstituentSupport
    (hn : 0 < n) (B C : BlockShape n) :
    letI := T.topology
    ∀ (σ : SmoothRep.{0, u, max (u + 1) v} ℂ (B.Levi F))
      (_hσ : σ.HasFiniteLength), IsLeviQuasicuspidal B σ.representation →
      ∀ (π : SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear n F)),
        IsSubquotient π ((T.normalizedParabolicInductionFunctor B).obj σ) →
        HasConstituentSupportIn
          ((T.normalizedParabolicInductionFunctor C).obj ((T.normalizedJacquetFunctor C).obj π))
          ((T.normalizedParabolicInductionFunctor B).obj σ) := by
  let := T.topology
  intro σ hσ hqc π hπ
  obtain ⟨h, hClass⟩ := localFieldMatrixQuasicuspidalCutClass.{u, v} F T n hn B C
  let I := T.normalizedParabolicInductionFunctor B
  let I' := T.normalizedParabolicInductionFunctor C
  let J := T.normalizedJacquetFunctor C
  let A := I.obj σ
  have hA : A.HasFiniteLength := (h B).1 σ hσ
  have hJA : (J.obj A).HasFiniteLength := (h C).2.2.1 A hA
  have hIJA : (I'.obj (J.obj A)).HasFiniteLength := (h C).1 _ hJA
  obtain ⟨m, hm⟩ := hClass σ hσ hqc
  simp only [map_ofRepresentation] at hm
  have hsupport := hasConstituentSupportIn_of_class_natural_multiple
    ⟨I'.obj (J.obj A), hIJA⟩ ⟨A, hA⟩ m hm
  have hJπ : IsSubquotient (J.obj π) (J.obj A) :=
    AllField.CuspidalSupport.normalizedJacquetSubquotient F T n C A π hπ
  have hIJπ := normalizedInduction_subquotient T C hJπ
  intro D hD hsub
  exact hsupport D hD (smoothSubquotientTransitivity ℂ _ _ _ D hsub hIJπ)

end Langlands.Aubert.General.RationalPointFamily.GL
