import Langlands.Representation.Aubert.General.FaceEdge
import Langlands.Representation.Aubert.General.AlternatingOperator
import Langlands.Representation.Aubert.General.TerminalLinear

/-! # The signed face map on normalized terminal functors -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General.FaceStage
open CutComplex
variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]

section
variable {Q M N : Subgroup G} (h : IsSemidirectDecomposition Q M N)
  (hc : IsClosed (N : Set G)) (b : B ≃ₜ* M)

local instance coarseAdditive : (coarseInduction.{uG,uV} h hc b).Additive where
  map_add {_ _} _ _ := by
    apply ObjectProperty.hom_ext
    ext x
    rfl

local instance coarseLinear : (coarseInduction.{uG,uV} h hc b).Linear ℂ where
  map_smul _ _ := by
    apply ObjectProperty.hom_ext
    ext x
    rfl

omit [LocallyCompactSpace B] [NonarchimedeanGroup B] in
theorem coarse_exact [T2Space G] (hQ : IsClosed (Q : Set G)) (hp : Continuous h.projection) :
    Derivative.Mirabolic.MapsShortExactIntertwiners (coarseInduction.{uG,uV} h hc b) := by
  intro A₁ A₂ A₃ i q hi hq hex
  obtain ⟨hi', hq', hex'⟩ := normalizedInductionFunctor_map_isShortExact (compactOpenCofinal_of_nonarchimedean G)
    h hc hQ hp ((SmoothRep.pullbackFunctor b.symm).map i)
    ((SmoothRep.pullbackFunctor b.symm).map q) ⟨hi, hq, hex⟩
  exact ⟨hi', hex', hq'⟩

end

attribute [local instance] coarseAdditive coarseLinear

/-- Terminal quotient functor in removed-root coordinates. -/
abbrev terminal (C : Complex.ParabolicFamily ι B) (k : ℕ) :=
  Complex.terminalFunctor.{uI,uG,max uI uV} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono k

/-- Map from an individual term through the homogeneous degree to its quotient. -/
abbrev intoTerminal (C : Complex.ParabolicFamily ι B) {k : ℕ}
    (s : {s : Finset ι // s.card = k}) :=
  Complex.summandInclusionNat.{uI,uG,uV} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono s ≫
  Complex.terminalProjectionNat.{uI,uG,max uI uV} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono k

namespace Comparison
variable {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G} (E : Comparison C D)
  [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))

/-- Restriction to the coarse Levi in inner coordinates. -/
abbrev restrict := coarseJacquet.{uG,max uI uG uV} E.dec E.closed E.b

/-- Induction from the same coordinates. -/
abbrev induce := coarseInduction.{uG,max uI uV} E.dec E.closed E.b

private def source :=
  ((Complex.signedQuotients.{uI,uG,uV} C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono).pre
    E.restrict.{uI,uG,uV}).post E.induce.{uI,uG,uV}
      (coarse_exact.{uG,max uI uV} E.dec E.closed E.b hQ E.projection)

private abbrev target (D : Complex.ParabolicFamily κ G)
    [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))] :=
  Complex.signedQuotients.{uI,uG,uV} D.P D.M D.U D.dec D.closed D.unimod D.anti D.mono

/-- Induce the inner terminal quotient and map it into the ambient quotient,
shifting the degree by the number of roots outside the face. -/
def terminalMap (k : ℕ) :
    (E.restrict.{uI,uG,uV} ⋙ terminal.{uI,uG,uV} C k) ⋙ E.induce.{uI,uG,uV} ⟶
      terminal.{uI,uG,uV} D (Fintype.card κ - Fintype.card ι + k) :=
  (E.source.{uI,uG,uV} hQ).faceDesc (target.{uI,uG,uV} D) E.e
    (fun s => (E.component.{uI,uG,uV} s).hom) (fun hst => E.edge_component.{uI,uG,uV} hst) k

theorem into_terminalMap {k : ℕ} (s : {s : Finset ι // s.card = k}) :
    Functor.whiskerRight (Functor.whiskerLeft E.restrict.{uI,uG,uV}
      (intoTerminal.{uI,uG,uV} C s)) E.induce.{uI,uG,uV} ≫ E.terminalMap.{uI,uG,uV} hQ k =
    faceSign E.e s.val • ((E.component.{uI,uG,uV} s.val).hom ≫
      intoTerminal.{uI,uG,uV} D (faceIndex E.e s)) := by
  have h := (E.source.{uI,uG,uV} hQ).inc_π_faceDesc (target.{uI,uG,uV} D) E.e
    (fun t => (E.component.{uI,uG,uV} t).hom) (fun hst => E.edge_component.{uI,uG,uV} hst) s
  apply NatTrans.ext
  funext A
  have h' := NatTrans.congr_app h A
  simp only [NatTrans.comp_app, NatTrans.app_smul] at h' ⊢
  rw [Functor.whiskerRight_app, Functor.whiskerLeft_app]
  unfold intoTerminal
  rw [NatTrans.comp_app, Functor.map_comp, Category.assoc]
  exact h'

end Comparison
end Langlands.Aubert.General.FaceStage
