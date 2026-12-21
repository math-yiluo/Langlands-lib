import Langlands.Endoscopy.CoTempered.RationalExponentReflectionStatement
import Langlands.Endoscopy.CoTempered.AubertLeviSupport
import Langlands.Representation.Aubert.General.CanonicalRationalJacquetCompatibilityProof
import Langlands.Representation.Aubert.General.RationalInvolutivityProof
import Langlands.Representation.Aubert.General.RationalOppositeJacquetFiniteLength
import Langlands.Representation.Aubert.General.DynamicLeviFiniteLengthAdmissibleProof

/-! # Transported support in the rational Jacquet identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered.AubertLevi
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    (D : RationalRealization F G)

abbrev jac (J : Finset D.chart.Roots) (π : SmoothRep.{0,u,max (u+1) v} ℂ G) :=
  (jacquetFunctor.{u,max (u+1) v} (D.rationalDecomp J) (D.rationalClosed J)).obj (D.rep π)

abbrev leviOp (J : Finset D.chart.Roots) :=
  canonicalRationalLeviAlternatingOperator.{u,v} D.chart.reductive D.chart.i D.chart.ν
    D.chart.maximal D.chart.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength J

/-- Apply involutivity before taking Jacquet modules so the observed constituent
lies on the side of an actual, unsigned Jacquet module. -/
theorem jacquet_class (J : Finset D.chart.Roots) (w : normalizer D) (hw : IsLongest D J w)
    (π π' : SmoothRep.{0,u,max (u+1) v} ℂ G) (hdual : D.IsAubertDual π π') :
    ∃ (hA : (jac D J π).HasFiniteLength) (hB : (jac D (opposite D J) π').HasFiniteLength)
      (z : ℤ), ofRepresentation _ hA = z • FiniteLengthGrothendieckGroup.pullback
        (transport D J w hw) (leviOp D (opposite D J) (ofRepresentation _ hB)) := by
  obtain ⟨I, _, hπ, hπ', he⟩ := hdual
  have ha : (D.rep π).HasFiniteLength := pullbackFunctor_preservesFiniteLength D.equiv π hπ
  have hb : (D.rep π').HasFiniteLength := pullbackFunctor_preservesFiniteLength D.equiv π' hπ'
  have hi : D.op.comp D.op = LinearMap.id :=
    (canonicalRationalInvolutivity_of_rational rationalInvolutivity.{u,v}) F _ D.chart.reductive _
      D.chart.i D.chart.maximal D.chart.ν D.chart.generic dynamicInductionFiniteLength
      dynamicJacquetFiniteLength
  have hr : ofRepresentation (D.rep π) ha =
      (-1 : ℤ) ^ I.card • D.op (ofRepresentation (D.rep π') hb) := by
    unfold RationalRealization.classMap at he
    rw [pullback_ofRepresentation _ _ _ ha, pullback_ofRepresentation _ _ _ hb] at he
    have h := LinearMap.congr_fun hi (ofRepresentation (D.rep π) ha)
    rw [LinearMap.comp_apply, he, map_smul, LinearMap.id_apply] at h
    exact h.symm
  let := weylFintype D
  let hfl := canonicalStandardParabolicFiniteLength.{u,v} D.chart.reductive D.chart.i D.chart.ν
    D.chart.maximal D.chart.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength
  let r := fun K => jacquetK0.{u,max (u+1) v} (D.rationalDecomp K) (D.rationalClosed K)
    (hfl K).2.2.1 (hfl K).2.2.2
  have hc : (r J).comp D.op = (FiniteLengthGrothendieckGroup.pullback (transport D J w hw)).comp
      ((leviOp D (opposite D J)).comp (r (opposite D J))) :=
    canonicalRationalJacquetCompatibility.{u,v} F _ D.chart.reductive _ D.chart.i D.chart.maximal
      D.chart.ν D.chart.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength J w hw
  refine ⟨(hfl J).2.2.1 _ ha, (hfl (opposite D J)).2.2.1 _ hb, (-1 : ℤ) ^ I.card, ?_⟩
  have ht := LinearMap.congr_fun hc (ofRepresentation (D.rep π') hb)
  simp only [LinearMap.comp_apply] at ht
  have ht' := congrArg (r J) hr
  rw [map_smul, ht] at ht'
  simp only [r, jacquetK0_ofRepresentation] at ht'
  exact ht'

abbrev innerDecomp (J : Finset D.chart.Roots) :=
  isSemidirectDecomposition_in_levi D.chart.i D.chart.ν standardLeviIntersection
    D.chart.reductive D.chart.maximal D.chart.generic J

abbrev innerClosed (J : Finset D.chart.Roots) (I : Finset J) :
    IsClosed (((unipotent D.chart.i D.chart.ν (leviIndex J I)).subgroupOf (stdLevi D J)) :
      Set (stdLevi D J)) :=
  (D.rationalClosed (leviIndex J I)).preimage continuous_subtype_val

abbrev innerTerm (J : Finset D.chart.Roots) (I : Finset J) :=
  letI := (canonicalStandardLevi_isClosed D.chart.i D.chart.ν J).locallyCompactSpace
  inductionJacquetFunctor.{u,max (u+1) v} (innerDecomp D J I) (innerClosed D J I)

/-- A constituent in a signed transported Levi identity can be traced to one
admissible actual term on an irreducible admissible constituent of the input. -/
theorem levi_detect_term {L : Type u} [Group L] [TopologicalSpace L]
    (J : Finset D.chart.Roots) (e : L ≃ₜ* stdLevi D J)
    (A Y : SmoothRep.{0,u,max (u+1) v} ℂ L) (B : SmoothRep.{0,u,max (u+1) v} ℂ (stdLevi D J))
    (hA : A.HasFiniteLength) (hB : B.HasFiniteLength) (z : ℤ)
    (he : ofRepresentation _ hA = z • FiniteLengthGrothendieckGroup.pullback e
      (leviOp D J (ofRepresentation _ hB))) (hi : Y.IsIrreducible) (hy : IsSubquotient Y A) :
    ∃ X : SmoothRep.{0,u,max (u+1) v} ℂ (stdLevi D J),
      X.IsIrreducible ∧ X.IsAdmissible ∧ IsSubquotient X B ∧
      ∃ I : Finset J, ((innerTerm D J I).obj X).IsAdmissible ∧
        IsSubquotient (SmoothRep.pullback e.symm Y) ((innerTerm D J I).obj X) := by
  let := (canonicalStandardLevi_isClosed D.chart.i D.chart.ν J).locallyCompactSpace
  let P := fun I : Finset J => (parabolic D.chart.i D.chart.ν (leviIndex J I)).subgroupOf (stdLevi D J)
  let M := fun I : Finset J => (stdLevi D (leviIndex J I)).subgroupOf (stdLevi D J)
  let U := fun I : Finset J => (unipotent D.chart.i D.chart.ν (leviIndex J I)).subgroupOf (stdLevi D J)
  have hfl := standardLeviParabolicFiniteLength.{u,v} D.chart.i D.chart.ν standardLeviIntersection
    D.chart.reductive D.chart.maximal D.chart.generic D.rationalClosed
    (standardParabolic_isClosed_of_standardCocharacterStatement D.chart.i D.chart.ν
      standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic)
    J (canonicalStandardLevi_isClosed D.chart.i D.chart.ν J)
    (canonicalStandardLeviProjection_continuous D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic J)
    (canonicalStandardLeviUnipotent_isLimitOfCompactSubgroups D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic J)
    (canonicalStandardLeviInduction_preservesFiniteLength D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic dynamicInductionFiniteLength J)
    (canonicalStandardLeviJacquet_preservesFiniteLength D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength J)
  obtain ⟨X, hX, hs, I, ht⟩ := detect_term.{u,max (u+1) v,u} P M U (innerDecomp D J)
    (innerClosed D J) hfl e A B hA hB z he Y hi hy
  have hadm := standardLevi_isAdmissible_of_hasFiniteLength.{u,v} D.chart.i D.chart.ν
    standardCocharacter D.chart.reductive D.chart.maximal D.chart.generic
    dynamicLeviFiniteLengthAdmissible J
  have hx := hasFiniteLength_of_isIrreducible hX
  exact ⟨X, hX, hadm X hx, hs, I, hadm _ (inductionJacquet_hasFiniteLength.{u,u,max (u+1) v} P M U
    (innerDecomp D J) (innerClosed D J) hfl I X hx), ht⟩

end Langlands.Endoscopy.CoTempered.AubertLevi
