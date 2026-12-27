import Langlands.Endoscopy.CoTempered.RationalAssembledLabels
import Langlands.Endoscopy.CoTempered.ComponentExtensionTerms

/-! # Character labels of reindexed extension systems in a rational chart -/

noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v j

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.General ComponentEuler

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

private theorem nontrivial_image {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] (E : RationalRealization F H)
    (A : SmoothRep.{0,u,max (u+1) v} ℂ H) (h : A.HasFiniteLength) [Nontrivial A] :
    Nontrivial (E.aubertFunctor.{u,v}.obj A) := by
  let P := SmoothRep.finiteLengthProperty.{u,max (u+1) v} H
  let X : P.FullSubcategory := ⟨A, h⟩
  by_contra! hn
  have hz : 𝟙 X = 0 := by
    apply E.aubertAction.{u,v}.map_injective
    apply P.ι.map_injective
    ext x
    exact @Subsingleton.elim (E.aubertFunctor.{u,v}.obj A) hn _ _
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  exact hx (congrArg (fun k : X ⟶ X => SmoothRep.hom k.hom x) hz)

attribute [local instance] LocalGroup.identity_locallyCompactSpace LocalGroup.identityHaar_isHaarMeasure

variable {L : LocalGroup.{u}} [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) (Z : CenterRanks) {κ : Type} [Fintype κ] [LinearOrder κ]
    (e : κ ≃ E.chart.Roots) (I : L.ExtensionSystem.{u,max (u+1) v} κ (extensionData C Z e))
    (π : L.Irr.{u,max (u+1) v})

local notation "A₀" => SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π)
local notation "S" => extensionData C Z e

/-- In the rank degree the connected terminal quotient is nonzero by
faithfulness of the finite-length Aubert action. -/
theorem Matches.labelNontrivial : Nontrivial ((C.connected.{u,u,max (u+1) v} (m.labelDegree.{u,v} π)).obj (A₀)) := by
  let h := π.val.exists_eq.choose_spec.choose
  let r := m.irreducibleRank.{u,v} (A := L.model π) h
  have : Nontrivial (A₀) := by
    have hi : (L.model π).representation.IsIrreducible := h
    have := (Representation.irreducible_iff_isSimpleModule_asModule (L.model π).representation).mp hi
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (L.model π).representation.asModule
  have ht := nontrivial_image.{u,v} E (A₀) r.property.1
  let f := SmoothRep.equivOfIso ((m.rankIso.{u,v} r.val).app ⟨A₀,r.property.2⟩)
  obtain ⟨x,y,hxy⟩ := ht.exists_pair_ne
  exact ⟨f.symm x, f.symm y, fun h => hxy (f.symm.injective h)⟩

/-- The support degree of the extension system agrees with the rational
rank degree for every label, independently of the ordering on the small index. -/
theorem Matches.extensionDegree : I.deg.{u,max (u+1) v} π = m.labelDegree.{u,v} π := by
  apply le_antisymm
  · by_contra! h
    have hz : Subsingleton (Complex.Degree.{0,u,max (u+1) v} (S).P (S).M (S).U (S).h (S).closed
        (A₀) (I.deg.{u,max (u+1) v} π)) := by
      refine ⟨fun x y => funext fun s => ?_⟩
      exact ((m.labelExact.{u,v} π).vanish (s.val.map e.toEmbedding)
        (by rw [Finset.card_map, s.property]; exact h)).elim _ _
    have hi : Representation.IsIrreducible (I.cokernel.{u,max (u+1) v} π) := I.terminal_irreducible.{u,max (u+1) v} π
    have := (Representation.irreducible_iff_isSimpleModule_asModule (I.cokernel.{u,max (u+1) v} π)).mp hi
    have hn : Nontrivial (I.terminal.{u,max (u+1) v} π) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (I.cokernel.{u,max (u+1) v} π).asModule
    exact (not_subsingleton (I.terminal.{u,max (u+1) v} π))
      (Complex.terminalProjection_surjective.{0,u,max (u+1) v} (S).P (S).M (S).U (S).h (S).closed
        (S).unimodular (S).hP (S).hU (A₀) (I.deg.{u,max (u+1) v} π)).subsingleton
  · by_contra! h
    have hz : Subsingleton (Complex.Degree.{u,u,max (u+1) v} C.P C.M C.U C.dec C.closed (A₀) (m.labelDegree.{u,v} π)) := by
      refine ⟨fun x y => funext fun s => ?_⟩
      have hs := I.vanish.{u,max (u+1) v} π (s.val.map e.symm.toEmbedding) (by
        rw [Finset.card_map, s.property]; exact h)
      change Subsingleton (Complex.Term.{u,u,max (u+1) v} C.P C.M C.U C.dec C.closed (A₀)
        ((s.val.map e.symm.toEmbedding).map e.toEmbedding)) at hs
      have he : (s.val.map e.symm.toEmbedding).map e.toEmbedding = s.val := by
        ext x
        simp
      rw [he] at hs
      exact hs.elim _ _
    have := m.labelNontrivial.{u,v} π
    exact (not_subsingleton ((C.connected.{u,u,max (u+1) v} (m.labelDegree.{u,v} π)).obj (A₀)))
      (Complex.terminalProjection_surjective.{u,u,max (u+1) v} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
        (A₀) (m.labelDegree.{u,v} π)).subsingleton

/-- Both character sums and the correct terminal degree for the prescribed extension. -/
theorem Matches.extensionTerms :
    LabelTerms.{u,max (u+1) v,u} C I.models π (m.labelDegree.{u,v} π) Z L.identityHaar :=
  extension_label.{u,max (u+1) v,u} C Z e I π (m.extensionDegree Z e I π) (m.labelExact π)

/-- Comparison with the actual dual in the extension system. -/
def Matches.extensionLabel :
    (m.assembled.{u,v}.obj (L.model π)).representation.Equiv
      (twist (Z.correction D) (I.models.sharp π).representation) :=
  m.assembledLabel Z I.models L.identityHaar π (m.extensionTerms Z e I π)

end Langlands.Endoscopy.CoTempered.RationalRealization
