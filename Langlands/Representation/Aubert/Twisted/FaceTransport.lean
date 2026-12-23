import Langlands.Representation.Aubert.General.FaceTerminal
import Langlands.Representation.Aubert.Twisted.ComplexAction
import Langlands.Representation.Aubert.Twisted.FaceOrientation

/-! # Component transport on the generators of the terminal quotient -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.Twisted
open General General.FaceStage

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A linear map intertwining two representations over a group automorphism. -/
structure Transport (θ : G ≃ₜ* G) (A B : SmoothRep.{0,uG,uV} ℂ G) where
  lin : A →ₗ[ℂ] B
  comm : ∀ (g : G) (v : A), lin (A.representation g v) = B.representation (θ g) (lin v)

namespace Transport

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {ι : Type uI} [LinearOrder ι] [Fintype ι] (C : Complex.ParabolicFamily ι G)
  (F : FamilyTwist C.P C.M C.U)
  {A B : SmoothRep.{0,uG,max uI uG uV} ℂ G} (T : Transport F.θ A B)

/-- Transport a single normalized term with an explicit identification of the target cut. -/
def term {s t : Finset ι} (hst : s.map F.a.toEmbedding = t) :
    Transport F.θ ((inductionJacquetFunctor.{uG,max uI uV} (C.dec s) (C.closed s)).obj A)
      ((inductionJacquetFunctor.{uG,max uI uV} (C.dec t) (C.closed t)).obj B) where
  lin := termTransport.{uI,uG,max uI uV} C.dec C.closed F A B T.lin T.comm hst
  comm := termTransport_representation.{uI,uG,max uI uV} C.dec C.closed F A B T.lin T.comm hst

/-- Transport the terminal quotient with the signed permutation of cuts. -/
def onTerminal (k : ℕ) :
    Transport F.θ ((terminal.{uI,uG,uV} C k).obj A) ((terminal.{uI,uG,uV} C k).obj B) where
  lin := terminalTwist.{uI,uG,max uI uV} C.dec C.closed C.unimod C.anti C.mono F A B T.lin T.comm k
  comm := terminalTwist_representation.{uI,uG,max uI uV} C.dec C.closed C.unimod C.anti C.mono F A B T.lin T.comm k

variable {k : ℕ} (s t : {s : Finset ι // s.card = k}) (hst : s.val.map F.a.toEmbedding = t.val)

omit [Fintype ι] in
private theorem single_eq (x : Complex.Term.{uI,uG,max uI uV} C.P C.M C.U C.dec C.closed A s.val)
    (r : {s : Finset ι // s.card = k}) (hr : r = s) (hrt : r.val.map F.a.toEmbedding = t.val) :
    termTransport.{uI,uG,max uI uV} C.dec C.closed F A B T.lin T.comm hrt
        ((Pi.single s x : Complex.Degree.{uI,uG,max uI uV} C.P C.M C.U C.dec C.closed A k) r) =
      termTransport.{uI,uG,max uI uV} C.dec C.closed F A B T.lin T.comm hst x := by
  subst r
  rw [Pi.single_eq_same]

omit [Fintype ι] in
theorem degree_single (x : Complex.Term.{uI,uG,max uI uV} C.P C.M C.U C.dec C.closed A s.val) :
    degreeTwist.{uI,uG,max uI uV} C.dec C.closed C.unimod C.anti C.mono F A B T.lin T.comm k (Pi.single s x) =
      orientationSign F.a s.val •
        (Pi.single t (termTransport.{uI,uG,max uI uV} C.dec C.closed F A B T.lin T.comm hst x) :
          Complex.Degree.{uI,uG,max uI uV} C.P C.M C.U C.dec C.closed B k) := by
  funext u
  rw [degreeTwist_apply.{uI,uG,max uI uV}, Pi.smul_apply]
  by_cases h : u = t
  · subst u
    have he : t.val.map F.a.symm.toEmbedding = s.val := by
      rw [← hst, map_map_symm]
    rw [Pi.single_eq_same, single_eq.{uI,uG,uV} C F T s t hst x
      ⟨_, (DiagramTwist.card_map_symm (a := F.a) t.val).trans t.property⟩ (Subtype.ext he)]
    rw [he]
  · have hne : (⟨_, (DiagramTwist.card_map_symm (a := F.a) u.val).trans u.property⟩ :
        {s : Finset ι // s.card = k}) ≠ s := by
      intro hr
      apply h
      apply Subtype.ext
      rw [← hst, ← hr]
      exact (map_symm_map F.a u.val).symm
    rw [Pi.single_eq_of_ne hne, map_zero, smul_zero, Pi.single_eq_of_ne h, smul_zero]

/-- The quotient map on a transported summand retains the signed inclusion formula. -/
theorem onTerminal_into (x : (inductionJacquetFunctor.{uG,max uI uV} (C.dec s.val)
    (C.closed s.val)).obj A) :
    (onTerminal.{uI,uG,uV} C F T k).lin (SmoothRep.hom ((intoTerminal.{uI,uG,uV} C s).app A) x) =
      orientationSign F.a s.val •
        SmoothRep.hom ((intoTerminal.{uI,uG,uV} C t).app B) ((term.{uI,uG,uV} C F T hst).lin x) := by
  change Complex.terminalProjection.{uI,uG,max uI uV} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono B k
      (degreeTwist.{uI,uG,max uI uV} C.dec C.closed C.unimod C.anti C.mono F A B T.lin T.comm k (Pi.single s x)) =
    orientationSign F.a s.val •
      Complex.terminalProjection.{uI,uG,max uI uV} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono B k
        (Pi.single t (termTransport.{uI,uG,max uI uV} C.dec C.closed F A B T.lin T.comm hst x))
  rw [degree_single.{uI,uG,uV} C F T s t hst, map_smul]

end Transport
end Langlands.Aubert.Twisted
