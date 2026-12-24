import Langlands.Representation.Aubert.Twisted.StableChart
import Langlands.Representation.Aubert.Twisted.TerminalTwist
import Langlands.Representation.Aubert.General.TerminalChart

/-! # Component operators under a change of coordinates on a terminal quotient -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open CategoryTheory
universe u v

namespace Langlands.Aubert.General.Complex.FamilyChart
open Twisted FaceStage

variable {ι G X : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
    [NonarchimedeanGroup X]
    {C : ParabolicFamily ι G} {B : ParabolicFamily ι X} (E : FamilyChart C B)
    (F : FamilyTwist C.P C.M C.U) (J : FamilyTwist B.P B.M B.U)
    (hθ : ∀ x, E.e (J.θ x) = F.θ (E.e x))
    {A A' : SmoothRep.{0,u,max u v} ℂ G} (T : Transport F.θ A A')
    (S : Transport J.θ (SmoothRep.pullback E.e A) (SmoothRep.pullback E.e A'))
    (hS : ∀ x : A, S.lin x = T.lin x)

include hθ hS in
private theorem term_component {s t : Finset ι} (h : s.map F.a.toEmbedding = t)
    (h' : s.map J.a.toEmbedding = t) (f : Term.{u,u,v} C.P C.M C.U C.dec C.closed A s) :
    SmoothRep.hom ((E.termIso.{u,u,v} t).app A').hom
      (termTransport.{u,u,v} C.dec C.closed F A A' T.lin T.comm h f) =
    termTransport.{u,u,v} B.dec B.closed J _ _ S.lin S.comm h'
      (SmoothRep.hom ((E.termIso.{u,u,v} s).app A).hom f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hs : F.θ.symm (E.e x) = E.e (J.θ.symm x) := by
    apply F.θ.injective
    rw [F.θ.apply_symm_apply, ← hθ, J.θ.apply_symm_apply]
  let j (a : Finset ι) (V : SmoothRep.{0,u,max u v} ℂ G) := SmoothRep.hom
    (GroupTransport.jacquetIsoApp (C.dec a) (B.dec a) E.e (E.levi a) (E.radical a)
      (C.closed a) (B.closed a) V).hom
  let w := Induction.eval (C.P s) (coefficientRepresentation C.P C.M C.U C.dec C.closed A s) f
  change j t A' (valueMap F A A' T.lin T.comm h (w (F.θ.symm (E.e x)))) =
    valueMap J _ _ S.lin S.comm h' (j s A (w (E.e (J.θ.symm x))))
  rw [hs]
  obtain ⟨y, hy⟩ := Jacquet.Localization.mk_surjective A.representation (C.U s) 1
    (w (E.e (J.θ.symm x)))
  rw [← hy]
  exact congrArg (Jacquet.Localization.mk (SmoothRep.pullback E.e A').representation (B.U t) 1)
    (hS y).symm

variable [LinearOrder ι] [Fintype ι] (ha : F.a = J.a)

omit [Fintype ι] in
include hθ hS ha in
private theorem degree_component (k : ℕ) (x : Degree.{u,u,v} C.P C.M C.U C.dec C.closed A k) :
    E.degree.{u,u,v} A' k
        (degreeTwist.{u,u,v} C.dec C.closed C.unimod C.anti C.mono F A A' T.lin T.comm k x) =
      degreeTwist.{u,u,v} B.dec B.closed B.unimod B.anti B.mono J _ _ S.lin S.comm k
        (E.degree.{u,u,v} A k x) := by
  funext t
  change SmoothRep.hom ((E.termIso.{u,u,v} t.val).app A').hom
    (degreeTwist.{u,u,v} C.dec C.closed C.unimod C.anti C.mono F A A' T.lin T.comm k x t) = _
  rcases F with ⟨θ,a,p,m,r⟩
  rcases J with ⟨σ,b,q,n,l⟩
  change a = b at ha
  subst b
  rw [degreeTwist_apply, degreeTwist_apply]
  refine Eq.trans (map_smul (SmoothRep.hom ((E.termIso.{u,u,v} t.val).app A').hom)
    (orientationSign a (t.val.map a.symm.toEmbedding)) _) ?_
  exact congrArg (fun z => orientationSign a (t.val.map a.symm.toEmbedding) • z)
    (E.term_component.{u,v} ⟨θ,a,p,m,r⟩ ⟨σ,a,q,n,l⟩ hθ T S hS
      (map_symm_map a t.val) (map_symm_map a t.val)
      (x ⟨_, (DiagramTwist.card_map_symm (a := a) t.val).trans t.property⟩))

include hθ hS ha in
/-- The change of coordinates on terminal quotients respects transports with the same
root permutation, provided the coefficient maps agree in the two coordinates. -/
theorem terminal_component (k : ℕ) (x : (terminal.{u,u,v} C k).obj A) :
    SmoothRep.hom ((E.terminalIso.{u,u,v} k).app A').hom ((T.onTerminal.{u,u,v} C F k).lin x) =
      (S.onTerminal.{u,u,v} B J k).lin (SmoothRep.hom ((E.terminalIso.{u,u,v} k).app A).hom x) := by
  obtain ⟨y, rfl⟩ := terminalProjection_surjective.{u,u,v} C.P C.M C.U C.dec C.closed C.unimod
    C.anti C.mono A k x
  exact congrArg (boundary B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono
    (SmoothRep.pullback E.e A') k).mkQ (E.degree_component F J hθ T S hS ha k y)

end Langlands.Aubert.General.Complex.FamilyChart

namespace Langlands.Aubert.Twisted.IndexTwo.TerminalData
open General General.FaceStage

variable {ι G X : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    [Group X] [TopologicalSpace X] [LocallyCompactSpace X] [NonarchimedeanGroup X]
    [LinearOrder ι] [Fintype ι] {D : IndexTwo H} (C : D.TerminalData ι)
    {B : Complex.ParabolicFamily ι X}
    (E : Complex.FamilyChart ⟨C.P,C.M,C.U,C.dec,C.closed,C.unimod,C.anti,C.mono⟩ B)

/-- Restrict the signed terminal functor and use the given connected coordinates. -/
def chartIso (k : ℕ) :
    C.fullFunctor.{u,u,v} k ⋙ chartRestriction E.e ≅
      chartRestriction E.e ⋙ terminal.{u,u,v} B k :=
  Functor.isoWhiskerRight (C.restriction k) (SmoothRep.pullbackFunctor E.e) ≪≫
    Functor.isoWhiskerLeft (SmoothRep.restrictSubgroupFunctor H) (E.terminalIso.{u,u,v} k)

/-- In the chart, the actual outside element acts through the signed transport
attached to its conjugation action on the connected family. -/
theorem chartIso_component (J : FamilyTwist B.P B.M B.U)
    (hθ : ∀ x, E.e (J.θ x) = D.conjugation (E.e x)) (ha : C.action.a = J.a)
    (A : SmoothRep.{0,u,max u v} ℂ G) (k : ℕ) (x : (C.fullFunctor.{u,u,v} k).obj A) :
    SmoothRep.hom ((C.chartIso.{u,v} E k).app A).hom
        (((C.fullFunctor.{u,u,v} k).obj A).representation D.ε x) =
      ((D.chartTransport E.e J.θ hθ A).onTerminal.{u,u,v} B J k).lin
        (SmoothRep.hom ((C.chartIso.{u,v} E k).app A).hom x) := by
  rw [C.full_epsilon]
  let T : Transport C.action.θ (SmoothRep.restrictSubgroup H A) (SmoothRep.restrictSubgroup H A) :=
    ⟨A.representation D.ε, C.component A⟩
  exact E.terminal_component.{u,v} C.action J (fun y => (hθ y).trans (C.conj _).symm)
    T (D.chartTransport E.e J.θ hθ A) (fun _ => rfl) ha k x

end Langlands.Aubert.Twisted.IndexTwo.TerminalData
