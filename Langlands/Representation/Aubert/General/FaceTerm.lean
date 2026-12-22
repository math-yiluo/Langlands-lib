import Langlands.Representation.Aubert.General.FaceCoefficient

/-! # A natural isomorphism for normalized terms on a conjugated face -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 490000
open CategoryTheory
universe uG uV

namespace Langlands.Aubert.General.FaceStage
open Jacquet.Localization Induction
variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {Q M N : Subgroup G} (h : IsSemidirectDecomposition Q M N) (hc : IsClosed (N : Set G))
  (b : B ≃ₜ* M) (n : G) {R L V : Subgroup B} {T D W : Subgroup G}
  (hR : IsSemidirectDecomposition R L V) (hcR : IsClosed (V : Set B))
  (hT : IsSemidirectDecomposition T D W) (hcT : IsClosed (W : Set G))
  (ht : IsProduct N b n R T) (hV : IsLimitOfCompactSubgroups V) (hw : IsProduct N b n V W)
  (hδ : IsUnimodularModulus N hc) (hδR : IsUnimodularModulus V hcR)
  (hδT : IsUnimodularModulus W hcT)
  (hp : Continuous h.projection) (A : SmoothRep.{0,uG,max uG uV} ℂ G)

/-- Induction from the coarse parabolic in the given Levi coordinates. -/
abbrev coarseInduction : SmoothRep.{0,uG,max uG uV} ℂ B ⥤ SmoothRep.{0,uG,max uG uV} ℂ G :=
  SmoothRep.pullbackFunctor b.symm ⋙ normalizedInductionFunctor h hc

/-- The inner term between coarse restriction and coarse induction. -/
abbrev stagedTerm := coarseJacquet.{uG,max uG uV} h hc b ⋙
  inductionJacquetFunctor.{uG,uV} hR hcR ⋙ coarseInduction.{uG,uV} h hc b

local notation "X" => Functor.obj (coarseJacquet h hc b) A

/-- Evaluate a section of a normalized induction–Jacquet term. -/
abbrev termEval (f : (inductionJacquetFunctor.{uG,uV} h hc).obj A) (g : G) :
    Coinvariants A.representation N 1 := eval Q (coeff.{uG,uV} h hc A) f g

/-- Evaluation in the induced representation in the chosen Levi coordinates. -/
abbrev coarseEval (Y : SmoothRep.{0,uG,max uG uV} ℂ B)
    (f : (coarseInduction.{uG,uV} h hc b).obj Y) (g : G) : Y :=
  eval Q (inducingRepresentation h hc (SmoothRep.pullback b.symm Y)) f g

private def toProjected (Y : SmoothRep.{0,uG,max uG uV} ℂ B) :
    ((coarseInduction.{uG,uV} h hc b).obj Y).representation.Equiv
      (smoothInduced Q (Langlands.twist (HaarModulus.closedHalfCharacter N hc Q h.le_normalizer)
        (Y.representation.comp (project h b)))) :=
  Representation.Equiv.refl _

/-- Evaluate twice, first at a translate and then at the identity. -/
abbrev stagedEval (f : (stagedTerm.{uG,uV} h hc b hR hcR).obj A) (g : G) :
    Coinvariants (X).representation V 1 :=
  termEval.{uG,uV} hR hcR (X)
    (coarseEval.{uG,uV} h hc b ((inductionJacquetFunctor.{uG,uV} hR hcR).obj (X)) f (n * g)) 1

/-- The term isomorphism for an individual representation. -/
def termIsoApp : (stagedTerm.{uG,uV} h hc b hR hcR).obj A ≅
    (inductionJacquetFunctor.{uG,uV} hT hcT).obj A := by
  let e := (flatten h hc b n R T ht (coeff.{uG,uV} hR hcR (X)) hδ hp).trans
    (smoothInducedEquiv T (coefficientEquiv.{uG,uV} h hc b n hR hcR hT hcT ht hV hw hδ hδR hδT A))
  let e' := (toProjected.{uG,uV} h hc b ((inductionJacquetFunctor.{uG,uV} hR hcR).obj (X))).trans e
  exact SmoothRep.mkIso e'

theorem termIsoApp_eval (f : (stagedTerm.{uG,uV} h hc b hR hcR).obj A) (g : G) :
    termEval.{uG,uV} hT hcT A (SmoothRep.hom (termIsoApp.{uG,uV} h hc b n hR hcR hT hcT ht hV hw hδ hδR hδT hp A).hom f) g =
      collapse h hc b n V W hV hw A (stagedEval.{uG,uV} h hc b n hR hcR A f g) := by
  change eval T (coeff.{uG,uV} hT hcT A)
    (smoothInducedEquiv T (coefficientEquiv.{uG,uV} h hc b n hR hcR hT hcT ht hV hw hδ hδR hδT A)
      (flatten h hc b n R T ht (coeff.{uG,uV} hR hcR (X)) hδ hp
        (toProjected.{uG,uV} h hc b ((inductionJacquetFunctor.{uG,uV} hR hcR).obj (X)) f))) g = _
  erw [smoothInducedEquiv_eval, flatten_eval]
  rfl

/-- On a conjugated face, restriction followed by the inner term and induction
identifies naturally with the fine normalized term. -/
def termIso : stagedTerm.{uG,uV} h hc b hR hcR ≅ inductionJacquetFunctor.{uG,uV} hT hcT := by
  refine NatIso.ofComponents (termIsoApp.{uG,uV} h hc b n hR hcR hT hcT ht hV hw hδ hδR hδT hp) ?_
  intro A A' φ
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change termEval.{uG,uV} hT hcT A' (SmoothRep.hom (termIsoApp.{uG,uV} h hc b n hR hcR hT hcT ht hV hw hδ hδR hδT hp A').hom
    (SmoothRep.hom ((stagedTerm.{uG,uV} h hc b hR hcR).map φ) f)) g =
    SmoothRep.hom ((jacquetFunctor hT hcT).map φ)
      (termEval.{uG,uV} hT hcT A (SmoothRep.hom (termIsoApp.{uG,uV} h hc b n hR hcR hT hcT ht hV hw hδ hδR hδT hp A).hom f) g)
  erw [termIsoApp_eval.{uG,uV}, termIsoApp_eval.{uG,uV}]
  change collapse h hc b n V W hV hw A'
    (SmoothRep.hom ((coarseJacquet h hc b ⋙ jacquetFunctor hR hcR).map φ)
      (stagedEval.{uG,uV} h hc b n hR hcR A f g)) = _
  obtain ⟨a, ha⟩ := doubleClass_surjective h hc b V A (stagedEval.{uG,uV} h hc b n hR hcR A f g)
  rw [← ha]
  change mk A'.representation W 1 (A'.representation n⁻¹ (SmoothRep.hom φ a)) =
    mk A'.representation W 1 (SmoothRep.hom φ (A.representation n⁻¹ a))
  rw [Representation.IntertwiningMap.isIntertwining]

end Langlands.Aubert.General.FaceStage
