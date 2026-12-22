import Langlands.Representation.Aubert.General.FaceSupport

/-! # The image of the Jacquet map from a conjugated face -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General.FaceStage.Comparison
open CutComplex Jacquet.Localization
variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G} (E : Comparison C D)
  [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))
  (A : SmoothRep.{0,uG,max uI uG uV} ℂ G) {k : ℕ} (s : {s : Finset ι // s.card = k})

/-- The image of the lifted section is the signed contribution of its original
summand to the ambient terminal quotient. -/
theorem terminalMap_sectionLift (F : (E.targetTerm.{uI,uG,uV} s.val).obj A) :
    SmoothRep.hom ((E.terminalMap.{uI,uG,uV} hQ k).app A) (E.sectionLift.{uI,uG,uV} A s F) =
      faceSign E.e s.val • SmoothRep.hom ((intoTerminal.{uI,uG,uV} D (faceIndex E.e s)).app A) F := by
  let f := SmoothRep.hom ((E.component.{uI,uG,uV} s.val).inv.app A) F
  have hcomp : SmoothRep.hom ((E.component.{uI,uG,uV} s.val).hom.app A) f = F :=
    (SmoothRep.equivOfIso ((E.component.{uI,uG,uV} s.val).app A)).toLinearEquiv.apply_symm_apply F
  have he := congrArg (fun p => SmoothRep.hom p f)
    (NatTrans.congr_app (E.into_terminalMap.{uI,uG,uV} hQ s) A)
  exact he.trans (congrArg (fun v => faceSign E.e s.val •
    SmoothRep.hom ((intoTerminal.{uI,uG,uV} D (faceIndex E.e s)).app A) v) hcomp)

variable {P M U : Subgroup G} (d : IsSemidirectDecomposition P M U)
    (hc : IsClosed (U : Set G)) (c : B ≃ₜ* M)
    (η : 𝟭 (SmoothRep.{0,uG,max uI uG uV} ℂ B) ⟶ E.induce.{uI,uG,uV} ⋙ coarseJacquet d hc c)

/-- Apply a unit into induction followed by Jacquet restriction, then the signed
face map inside that restriction. -/
def jacquetMap (k : ℕ) :
    E.restrict.{uI,uG,uV} ⋙ terminal.{uI,uG,uV} C k ⟶
      terminal.{uI,uG,uV} D (Fintype.card κ - Fintype.card ι + k) ⋙ coarseJacquet d hc c :=
  Functor.whiskerLeft (E.restrict.{uI,uG,uV} ⋙ terminal.{uI,uG,uV} C k) η ≫
    Functor.whiskerRight (E.terminalMap.{uI,uG,uV} hQ k) (coarseJacquet d hc c)

/-- If the unit covers the classes of sections supported on `S`, then this map
covers the classes contributed by every face summand with translated support in `S`. -/
theorem jacquetMap_range (S : Set G)
    (hS : ∀ (z : B) (y : G), y ∈ S → (E.b z : G) * y ∈ S)
    (hη : ∀ (Y : SmoothRep.{0,uG,max uI uG uV} ℂ B) (f : E.induce.{uI,uG,uV}.obj Y),
      (∀ y : G, y ∉ S → coarseEval.{uG,max uI uV} E.dec E.closed E.b Y f y = 0) →
        ∃ v : Y, SmoothRep.hom (η.app Y) v = Jacquet.Localization.mk (E.induce.{uI,uG,uV}.obj Y).representation U 1 f)
    (F : (E.targetTerm.{uI,uG,uV} s.val).obj A)
    (hF : ∀ g : G, E.n * g ∉ S →
      termEval.{uG,max uI uV} (D.dec (face E.e s.val)) (D.closed (face E.e s.val)) A F g = 0) :
    ∃ v : (terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj A),
      SmoothRep.hom ((E.jacquetMap.{uI,uG,uV} hQ d hc c η k).app A) v =
        Jacquet.Localization.mk ((terminal.{uI,uG,uV} D (Fintype.card κ - Fintype.card ι + k)).obj A).representation U 1
          (SmoothRep.hom ((intoTerminal.{uI,uG,uV} D (faceIndex E.e s)).app A) F) := by
  let Y := (terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj A)
  let Z := (terminal.{uI,uG,uV} D (Fintype.card κ - Fintype.card ι + k)).obj A
  let φ := (E.terminalMap.{uI,uG,uV} hQ k).app A
  obtain ⟨v, hv⟩ := hη Y (E.sectionLift.{uI,uG,uV} A s F)
    (E.sectionLift_support.{uI,uG,uV} A s S hS F hF)
  refine ⟨(faceSign E.e s.val)⁻¹ • v, ?_⟩
  erw [map_smul]
  change (faceSign E.e s.val)⁻¹ •
    SmoothRep.hom ((coarseJacquet d hc c).map φ) (SmoothRep.hom (η.app Y) v) = _
  rw [hv]
  change (faceSign E.e s.val)⁻¹ • Jacquet.Localization.mk Z.representation U 1
    (SmoothRep.hom φ (E.sectionLift.{uI,uG,uV} A s F)) = _
  unfold φ
  erw [E.terminalMap_sectionLift.{uI,uG,uV}, map_smul, inv_smul_smul₀ (faceSign_ne_zero E.e s.val)]

end Langlands.Aubert.General.FaceStage.Comparison
