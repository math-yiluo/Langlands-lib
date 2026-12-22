import Langlands.Representation.Aubert.General.FaceTerm
import Langlands.Representation.Aubert.General.TerminalChart
import Langlands.Representation.Aubert.General.ComplexSignedQuotients

/-! # Compatibility of the comparison on a conjugated face with all transitions -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General.FaceStage
open Jacquet.Localization CutComplex
variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]

/-- A single conjugation and Levi chart relate the inner family to a whole face
of the ambient family, in removed-root coordinates. -/
structure Comparison (C : Complex.ParabolicFamily ι B) (D : Complex.ParabolicFamily κ G) where
  Q : Subgroup G
  M : Subgroup G
  N : Subgroup G
  dec : IsSemidirectDecomposition Q M N
  closed : IsClosed (N : Set G)
  unimod : IsUnimodularModulus N closed
  projection : Continuous dec.projection
  b : B ≃ₜ* M
  n : G
  e : ι ↪ κ
  parabolic : ∀ s, IsProduct N b n (C.P s) (D.P (face e s))
  radical : ∀ s, IsProduct N b n (C.U s) (D.U (face e s))
  limit : ∀ s, IsLimitOfCompactSubgroups (C.U s)

namespace Comparison
variable {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G} (E : Comparison C D)

/-- The inner normalized terms between the coarse functors. -/
abbrev sourceTerm (s : Finset ι) :=
  stagedTerm.{uG,max uI uV} E.dec E.closed E.b (C.dec s) (C.closed s)

/-- The corresponding term in the ambient complex. -/
abbrev targetTerm (s : Finset ι) :=
  inductionJacquetFunctor.{uG,max uI uV} (D.dec (face E.e s)) (D.closed (face E.e s))

/-- Comparison on a single term of the face. -/
def component (s : Finset ι) : E.sourceTerm.{uI,uG,uV} s ≅ E.targetTerm.{uI,uG,uV} s :=
  termIso.{uG,max uI uV} E.dec E.closed E.b E.n (C.dec s) (C.closed s)
    (D.dec (face E.e s)) (D.closed (face E.e s)) (E.parabolic s) (E.limit s) (E.radical s)
    E.unimod (C.unimod s) (D.unimod (face E.e s)) E.projection

/-- Inner edge after restriction and induction in the fixed chart. -/
abbrev sourceEdge {s t : Finset ι} (hst : s ⊆ t) :
    E.sourceTerm.{uI,uG,uV} s ⟶ E.sourceTerm.{uI,uG,uV} t :=
  Functor.whiskerRight (Functor.whiskerLeft (coarseJacquet.{uG,max uG uI uV} E.dec E.closed E.b)
    (Complex.edgeNat.{uI,uG,uV} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono hst))
    (coarseInduction.{uG,max uI uV} E.dec E.closed E.b)

/-- Ambient edge between the corresponding face indices. -/
abbrev targetEdge {s t : Finset ι} (hst : s ⊆ t) :
    E.targetTerm.{uI,uG,uV} s ⟶ E.targetTerm.{uI,uG,uV} t :=
  Complex.edgeNat.{uI,uG,uV} D.P D.M D.U D.dec D.closed D.unimod D.anti D.mono (face_mono E.e hst)

variable (A : SmoothRep.{0,uG,max uI uG uV} ℂ G)

omit [LinearOrder ι] in
theorem component_eval (s : Finset ι) (f : (E.sourceTerm.{uI,uG,uV} s).obj A) (g : G) :
    termEval.{uG,max uI uV} (D.dec (face E.e s)) (D.closed (face E.e s)) A
        (SmoothRep.hom ((E.component.{uI,uG,uV} s).hom.app A) f) g =
      collapse E.dec E.closed E.b E.n (C.U s) (D.U (face E.e s)) (E.limit s) (E.radical s) A
        (stagedEval.{uG,max uI uV} E.dec E.closed E.b E.n (C.dec s) (C.closed s) A f g) :=
  termIsoApp_eval.{uG,max uI uV} E.dec E.closed E.b E.n (C.dec s) (C.closed s)
    (D.dec (face E.e s)) (D.closed (face E.e s)) (E.parabolic s) (E.limit s) (E.radical s)
    E.unimod (C.unimod s) (D.unimod (face E.e s)) E.projection A f g

/-- Compatibility before inserting any orientation signs. -/
theorem edge_component {s t : Finset ι} (hst : s ⊆ t) :
    E.sourceEdge.{uI,uG,uV} hst ≫ (E.component.{uI,uG,uV} t).hom =
      (E.component.{uI,uG,uV} s).hom ≫ E.targetEdge.{uI,uG,uV} hst := by
  apply NatTrans.ext
  funext A
  apply SmoothRep.hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change termEval.{uG,max uI uV} (D.dec (face E.e t)) (D.closed (face E.e t)) A
      (SmoothRep.hom ((E.component.{uI,uG,uV} t).hom.app A)
        (SmoothRep.hom ((E.sourceEdge.{uI,uG,uV} hst).app A) f)) g =
    transitionLinear _ _ (D.mono (face_mono E.e hst)) 1 1 (fun _ => rfl) A.representation
      (termEval.{uG,max uI uV} (D.dec (face E.e s)) (D.closed (face E.e s)) A
        (SmoothRep.hom ((E.component.{uI,uG,uV} s).hom.app A) f) g)
  erw [E.component_eval.{uI,uG,uV}, E.component_eval.{uI,uG,uV}]
  let v := stagedEval.{uG,max uI uV} E.dec E.closed E.b E.n (C.dec s) (C.closed s) A f g
  change collapse E.dec E.closed E.b E.n (C.U t) (D.U (face E.e t)) (E.limit t) (E.radical t) A
    (transitionLinear _ _ (C.mono hst) 1 1 (fun _ => rfl)
      ((coarseJacquet E.dec E.closed E.b).obj A).representation v) = _
  obtain ⟨a, ha⟩ := doubleClass_surjective E.dec E.closed E.b (C.U s) A v
  unfold v at *
  rw [← ha]
  rfl

end Comparison
end Langlands.Aubert.General.FaceStage
