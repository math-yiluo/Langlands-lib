import Langlands.Representation.Aubert.General.FaceTerminal
import Langlands.Representation.Aubert.General.AssociatedLeviSurvivingStep
import Langlands.Representation.Aubert.General.AssociatedLeviSupport

/-! # Representative sections for the Jacquet module of the terminal quotient -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General.JacquetComplex
open FaceStage StandardComplex CorrectedFiltration Group.RelativeWeylIndexing

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
  {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
  (P M U : Finset ι → Subgroup G)
  (h : ∀ J, IsSemidirectDecomposition (P J) (M J) (U J))
  (hc : ∀ J, IsClosed (U J : Set G))
  (hδ : ∀ J, IsUnimodularModulus (U J) (hc J))
  (hP : Monotone P) (hU : Antitone U)
  (A : SmoothRep.{0,uG,max uI uG uV} ℂ G) (I : Finset ι)

/-- The standard subgroups written in removed coordinates. -/
def removedParabolicFamily : Complex.ParabolicFamily ι G where
  P := removedFamily P
  M := removedFamily M
  U := removedFamily U
  dec s := h (Finset.univ \ s)
  closed s := hc (Finset.univ \ s)
  unimod s := hδ (Finset.univ \ s)
  anti := removedFamily_antitone hP
  mono := removedFamily_monotone hU

local notation "D" => removedParabolicFamily P M U h hc hδ hP hU

/-- The finite product comparison identifies the inclusion of a single
Jacquet coordinate with taking coinvariants of the original inclusion. -/
theorem coordinateLinear_mk {d : ℕ} (s : {s : Finset ι // s.card = d})
    (F : term.{uI,uG,max uI uV} P M U h hc A s.val) :
    coordinateLinear.{uI,uG,max uI uV} P M U h hc hδ hP hU A I d s
      (Jacquet.Localization.mk (term P M U h hc A s.val).representation (U I) 1 F) =
    Jacquet.Localization.mk (degreeObject P M U h hc A d).representation (U I) 1
      (SmoothRep.hom (Complex.summandInclusion.{uI,uG,uV} (D).P (D).M (D).U
        (D).dec (D).closed A s) F) := by
  apply (jacquetDegreeEquiv.{uI,uG,max uI uV} P M U h hc hδ hP hU A I d).injective
  rw [jacquetDegreeEquiv_coordinateLinear, jacquetDegreeEquiv_mk]
  funext t
  rw [degreeQuotient_apply]
  change _ = Jacquet.Localization.mk (term P M U h hc A t.val).representation (U I) 1
    ((Pi.single (M := fun s : {s : Finset ι // s.card = d} =>
      ↥(term.{uI,uG,max uI uV} P M U h hc A s.val)) s F) t)
  by_cases ht : t = s
  · subst t
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, map_zero]
    rfl

variable (T : Subgroup G) [Fintype (Group.RelativeWeyl.Weyl T)]
  [DecidableEq (Group.RelativeWeyl.Weyl T)]
  {Mx : CoxeterMatrix ι} (cs : CoxeterSystem Mx (Group.RelativeWeyl.Weyl T))

local notation "s₀" => associatedCoordinate cs I
local notation "i₀" => associatedGrade cs I
local notation "d₀" => Complex.terminalDegree I

/-- Every class after Jacquet restriction of the sharp object is represented
by a section in the surviving coordinate, supported on the surviving cell. -/
theorem exists_surviving_section
    (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups (U I))
    (hcover : IsBruhatCover T (P ∅) (P I))
    (hsurj : ∀ k, k + 1 = d₀ → ∀ i, i₀ < i → i < (Support.rankOrderedList cs.length).length →
      Function.Surjective (gradedDifferential.{uI,uG,max uI uV} P M U h hc hδ hP hU T cs A I i k))
    (m : G) (H : SurvivingSupportHypotheses P T cs I (s₀).val i₀ m)
    (v : (jacquetFunctor.{uG,max uI uG uV} (h I) (hc I)).obj ((terminal.{uI,uG,uV} D d₀).obj A)) :
    ∃ F : term.{uI,uG,max uI uV} P M U h hc A (s₀).val,
      (∀ g : G, termEval.{uG,max uI uV} ((D).dec (s₀).val) ((D).closed (s₀).val) A F g ≠ 0 →
        ∃ p ∈ P (associatedSubset cs I), ∃ q ∈ P I, g = p * m⁻¹ * q) ∧
      Jacquet.Localization.mk ((terminal.{uI,uG,uV} D d₀).obj A).representation (U I) 1
        (SmoothRep.hom ((intoTerminal.{uI,uG,uV} D s₀).app A) F) = v := by
  let e := (jacquetSharpCokernelIso.{uI,uG,max uI uV} P M U h hc hδ hP hU I hUc).app A
  obtain ⟨x, hx⟩ := cokernelCoordinate_surjective.{uI,uG,max uI uV} P M U h hc hδ hP hU T cs
    A I d₀ s₀ i₀ hcover (modifiedSupport_other_eq_empty cs I)
    (length_rankOrderedList_le_associatedGrade_succ cs I) hsurj (SmoothRep.hom e.inv v)
  obtain ⟨F, hF, he⟩ : ∃ F ∈ inductionStep.{uI,uG,max uI uV} P M U h hc T cs A I (s₀).val (i₀ + 1),
      Jacquet.Localization.mk (term P M U h hc A (s₀).val).representation (U I) 1 F = x.val := x.property
  refine ⟨F, ?_, ?_⟩
  · intro g hg
    have hup : g ∈ groupSupport P T cs I (s₀).val (i₀ + 1) := hF g hg
    have hlo : g ∉ groupSupport P T cs I (s₀).val i₀ := by
      rintro ⟨a, ha, -⟩
      rw [modifiedSupport_associatedCoordinate_eq_empty] at ha
      exact ha
    have hcell := H.sdiff_eq
    rw [univ_sdiff_associatedCoordinate] at hcell
    exact hcell.subset ⟨hup, hlo⟩
  · let y := coordinateLinear.{uI,uG,max uI uV} P M U h hc hδ hP hU A I d₀ s₀ x.val
    have hy := congrArg (fun f => SmoothRep.hom f y) (NatTrans.congr_app
      (jacquetSharpCokernelIso_projection_nat.{uI,uG,max uI uV} P M U h hc hδ hP hU I hUc) A)
    change SmoothRep.hom e.hom
      (cokernelCoordinate.{uI,uG,max uI uV} P M U h hc hδ hP hU T cs A I d₀ s₀ (i₀ + 1) x) =
      SmoothRep.hom ((jacquetFunctor.{uG,max uI uG uV} (h I) (hc I)).map
        ((sharpProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU I).app A)) y at hy
    have hv : SmoothRep.hom e.hom (SmoothRep.hom e.inv v) = v :=
      (SmoothRep.equivOfIso e).toLinearEquiv.apply_symm_apply v
    dsimp only [y] at hy
    rw [hx, hv, ← he, coordinateLinear_mk] at hy
    exact hy.symm

end Langlands.Aubert.General.JacquetComplex
