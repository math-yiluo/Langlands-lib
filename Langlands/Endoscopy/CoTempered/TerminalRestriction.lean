import Langlands.Endoscopy.CoTempered.TerminalOperatorModel
import Langlands.Representation.Aubert.Twisted.OppositeInduction
import Langlands.Representation.Category.Twist

/-! # Restricting the signed terminal comparison on a fixed support -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered.TerminalOperatorModel
open _root_.CategoryTheory Langlands.Aubert.Twisted

universe i g r
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [Fintype ι] [LinearOrder ι]
    {D : IndexTwo H} (C : D.TerminalData ι) (k : ℕ)
    {Q : ObjectProperty (SmoothRep.{0,g,max i g r} ℂ H)}
    {J : Q.FullSubcategory ⥤ Q.FullSubcategory}
    {S : ObjectProperty Q.FullSubcategory}
    (d : S.ι ⋙ Q.ι ⋙ C.connected.{i,g,max i g r} k ≅ S.ι ⋙ J ⋙ Q.ι)
    {A X A' X' : SmoothRep.{0,g,max i g r} ℂ G}
    (hA : Q (SmoothRep.restrictSubgroup H A)) (hX : Q (SmoothRep.restrictSubgroup H X))
    (s : S ⟨SmoothRep.restrictSubgroup H A, hA⟩)
    (e : (C.fullFunctor.{i,g,max i g r} k).obj A ≅ X)

/-- Compare one signed terminal object with its full target, identifying its
restriction with the given connected duality only on the source support. -/
def ofTerminal : TerminalOperatorModel H.subtype Q J (C.fullFunctor.{i,g,max i g r} k) 1
    X.representation A.representation where
  trivial _ := rfl
  smooth := (SmoothRep.restrictSubgroup H X).isSmooth
  mem := hX
  source := (SmoothRep.restrictSubgroup H A).isSmooth
  belongs := hA
  full := A.isSmooth
  ident := SmoothRep.equivOfIso ((C.restriction.{i,g,max i g r} k).app A ≪≫
    d.app ⟨⟨SmoothRep.restrictSubgroup H A, hA⟩, s⟩)
  total := (SmoothRep.equivOfIso e).trans (equivOfRepresentationEq (twist_one X.representation).symm)

variable (hA' : Q (SmoothRep.restrictSubgroup H A')) (hX' : Q (SmoothRep.restrictSubgroup H X'))
    (s' : S ⟨SmoothRep.restrictSubgroup H A', hA'⟩)
    (e' : (C.fullFunctor.{i,g,max i g r} k).obj A' ≅ X')

/-- Naturality holds even for maps mixing the restricted summands. -/
theorem ofTerminal_natural (f : A.representation.IntertwiningMap A'.representation) :
    (ofTerminal C k d hA hX s e).Natural (ofTerminal C k d hA' hX' s' e') f := by
  let u : (⟨⟨SmoothRep.restrictSubgroup H A, hA⟩, s⟩ : S.FullSubcategory) ⟶
      (⟨⟨SmoothRep.restrictSubgroup H A', hA'⟩, s'⟩ : S.FullSubcategory) :=
    ObjectProperty.homMk (ObjectProperty.homMk ((SmoothRep.restrictSubgroupFunctor H).map
      (SmoothRep.ofHom (A := A) (B := A') f)))
  intro x
  have h := d.hom.naturality u
  exact congrArg (fun v : (C.connected.{i,g,max i g r} k).obj (SmoothRep.restrictSubgroup H A) ⟶
    (J.obj ⟨SmoothRep.restrictSubgroup H A', hA'⟩).obj => SmoothRep.hom v x) h

variable {L : Type g} [Group L] [TopologicalSpace L]
    {QL : ObjectProperty (SmoothRep.{0,g,max i g r} ℂ L)}
    [J.Additive] [J.Linear ℂ] [J.Faithful]
    (I : QL.FullSubcategory ⥤ Q.FullSubcategory) [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) (hR : Function.Bijective R)

/-- Use one full isomorphism both for the designated operator and for every
other endomorphism of the source. -/
def terminalModel : AubertModel.{g,max i g r,g} X.representation B A.representation R :=
  (ofTerminal C k d hA hX s e).model I B R hR (ofTerminal_natural C k d hA hX s e hA hX s e)

theorem terminalModel_fullEndomorphisms (stable : Q.IsStableUnderRetracts) :
    (terminalModel C k d hA hX s e I B R hR).FullEndomorphisms :=
  (ofTerminal C k d hA hX s e).fullEndomorphisms I B R hR
    (ofTerminal_natural C k d hA hX s e hA hX s e) stable

end Langlands.Endoscopy.CoTempered.TerminalOperatorModel
