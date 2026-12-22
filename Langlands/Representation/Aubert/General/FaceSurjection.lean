import Langlands.Representation.Aubert.General.FaceCell
import Langlands.Representation.Aubert.General.FaceGeometry
import Langlands.Representation.Aubert.General.FaceLongest
import Langlands.Representation.Aubert.General.FaceSurvivor

/-! # Surjectivity of the face comparison after inner Jacquet restriction -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General.FaceStage
open Finset
open CutComplex Jacquet.Localization
variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]

/-- A degree index with all retained labels in the embedding comes from the face. -/
theorem exists_faceIndex (e : ι ↪ κ) (k : ℕ)
    (t : {t : Finset κ // t.card = Fintype.card κ - Fintype.card ι + k})
    (ht : univ \ t.val ⊆ univ.map e) :
    ∃ s : {s : Finset ι // s.card = k}, faceIndex e s = t := by
  obtain ⟨u, _, hu⟩ := subset_map_iff.mp ht
  have he : face e (univ \ u) = t.val := by
    have he' : univ \ face e (univ \ u) = univ \ t.val := by
      rw [face_compl, hu, show univ \ (univ \ u) = u by ext; simp]
    ext x
    apply not_iff_not.mp
    simpa using (show x ∈ univ \ face e (univ \ u) ↔ x ∈ univ \ t.val by rw [he'])
  have hcard := congrArg Finset.card he
  rw [face_card, t.property] at hcard
  exact ⟨⟨_, Nat.add_left_cancel hcard⟩, Subtype.ext he⟩

omit [LocallyCompactSpace B] in
/-- Passing from a fine class at the identity conjugation to the iterated class. -/
theorem doubleClass_eq_of_mk_eq {P M U : Subgroup G}
    (d : IsSemidirectDecomposition P M U) (hc : IsClosed (U : Set G)) (b : B ≃ₜ* M)
    {V : Subgroup B} {W : Subgroup G} (hV : IsLimitOfCompactSubgroups V)
    (hw : IsProduct U b 1 V W) (A : SmoothRep.{0,uG,uV} ℂ G) {x y : A}
    (h : mk A.representation W 1 x = mk A.representation W 1 y) :
    doubleClass d hc b V A x = doubleClass d hc b V A y := by
  have he := congrArg (expand d hc b 1 V W hV hw A) h
  change doubleClass d hc b V A (A.representation 1 x) =
    doubleClass d hc b V A (A.representation 1 y) at he
  simpa using he

namespace Comparison
variable {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G} (E : Comparison C D)
  {P U : Subgroup G} (d : IsSemidirectDecomposition P E.M U) (hc : IsClosed (U : Set G))
  (η : 𝟭 (SmoothRep.{0,uG,max uI uG uV} ℂ E.M) ⟶
    normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed ⋙ jacquetFunctor d hc)

variable [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))

variable {R L V : Subgroup B} (r : IsSemidirectDecomposition R L V) (hr : IsClosed (V : Set B))

/-- Apply an inner Jacquet functor to the signed comparison. -/
def innerCellMap (k : ℕ) :=
  Functor.whiskerRight (E.cellMap.{uI,uG,uV} d hc η hQ k) (jacquetFunctor r hr)

variable
    (hη : ∀ (Y : SmoothRep.{0,uG,max uI uG uV} ℂ E.M)
        (f : (normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed).obj Y),
      (∀ y : G, Induction.eval E.Q (inducingRepresentation E.dec E.closed Y) f y ≠ 0 →
        ∃ q ∈ E.Q, ∃ u ∈ U, y = q * u) →
      ∃ v : Y, SmoothRep.hom (η.app Y) v = Jacquet.Localization.mk
        ((normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed).obj Y).representation U 1 f)
  (A : SmoothRep.{0,uG,max uI uG uV} ℂ G)

include hη in
/-- A coordinate supplying representatives supported over the open cell
suffices for surjectivity after taking inner coinvariants. -/
theorem innerCellMap_surjective_of_section {W : Subgroup G} (hV : IsLimitOfCompactSubgroups V)
    (hw : IsProduct U E.b 1 V W) (k l : ℕ) (hl : l = Fintype.card κ - Fintype.card ι + k)
    (t : {t : Finset κ // t.card = l}) (ht : univ \ t.val ⊆ univ.map E.e)
    (hrep : ∀ a : (terminal.{uI,uG,uV} D l).obj A,
      ∃ F : (inductionJacquetFunctor.{uG,max uI uV} (D.dec t.val) (D.closed t.val)).obj A,
        (∀ g : G, termEval.{uG,max uI uV} (D.dec t.val) (D.closed t.val) A F g ≠ 0 →
          ∃ q ∈ E.Q, ∃ u ∈ U, E.n * g = q * u) ∧
        Jacquet.Localization.mk ((terminal.{uI,uG,uV} D l).obj A).representation W 1
            (SmoothRep.hom ((intoTerminal.{uI,uG,uV} D t).app A) F) =
          Jacquet.Localization.mk ((terminal.{uI,uG,uV} D l).obj A).representation W 1 a) :
    Function.Surjective (SmoothRep.hom ((E.innerCellMap.{uI,uG,uV} d hc η hQ r hr k).app A)) := by
  subst l
  obtain ⟨s, rfl⟩ := exists_faceIndex E.e k t ht
  let X := (terminal.{uI,uG,uV} D (Fintype.card κ - Fintype.card ι + k)).obj A
  let Y := (terminal.{uI,uG,uV} C k).obj (E.restrict.{uI,uG,uV}.obj A)
  intro z
  obtain ⟨a, rfl⟩ := doubleClass_surjective d hc E.b V X z
  obtain ⟨F, hF, he⟩ := hrep a
  obtain ⟨v, hv⟩ := E.cellMap_range.{uI,uG,uV} d hc η hQ hη A s F hF
  refine ⟨Jacquet.Localization.mk Y.representation V 1 v, ?_⟩
  change Jacquet.Localization.mk ((coarseJacquet d hc E.b).obj X).representation V 1
    (SmoothRep.hom ((E.cellMap.{uI,uG,uV} d hc η hQ k).app A) v) = _
  rw [hv]
  exact doubleClass_eq_of_mk_eq d hc E.b hV hw X he

end Comparison

open CorrectedFiltration Group.RelativeWeylIndexing JacquetComplex

variable
  (P M U : Finset κ → Subgroup G)
  (h : ∀ J, IsSemidirectDecomposition (P J) (M J) (U J))
  (hc : ∀ J, IsClosed (U J : Set G))
  (hδ : ∀ J, IsUnimodularModulus (U J) (hc J))
  (hP : Monotone P) (hU : Antitone U)
  (A : SmoothRep.{0,uG,max uI uG uV} ℂ G) {I K : Finset κ}
  (T : Subgroup G) [Fintype (Group.RelativeWeyl.Weyl T)]
  [DecidableEq (Group.RelativeWeyl.Weyl T)] {Mx : CoxeterMatrix κ} (cs : ActualCoxeterSystem T Mx)

local notation "D₀" => removedParabolicFamily P M U h hc hδ hP hU

variable {C : Complex.ParabolicFamily ι B}
  (E : Comparison C (removedParabolicFamily P M U h hc hδ hP hU))
  (d : IsSemidirectDecomposition (P K) E.M (U K))
  (η : 𝟭 (SmoothRep.{0,uG,max uI uG uV} ℂ E.M) ⟶
    normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed ⋙ jacquetFunctor d (hc K))
  [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient
    ((removedParabolicFamily P M U h hc hδ hP hU).P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))
  {R L V : Subgroup B} (r : IsSemidirectDecomposition R L V) (hr : IsClosed (V : Set B))

local notation "s₀" => associatedCoordinate cs I
local notation "i₀" => associatedGrade cs I
local notation "d₀" => Complex.terminalDegree I

/-- The surviving section at any retained subset of the coarse Levi supplies
surjectivity of the comparison tested at its inner parabolic. -/
theorem innerCellMap_surjective (hIK : I ⊆ K)
    (he : univ.map E.e = associatedSubset cs K)
    (hM : actualLeviWeylIdentification T M cs) (hMK : M K ≤ E.M)
    (n : Group.RelativeWeyl.normalizer T) (hn : QuotientGroup.mk n = longestRep cs K)
    (hen : E.n = (n : G))
    (hconj : ∀ x : G, x ∈ P (associatedSubset cs K) ↔ E.n * x * E.n⁻¹ ∈ E.Q)
    (hV : IsLimitOfCompactSubgroups V) (hw : IsProduct (U K) E.b 1 V (U I))
    (hη : ∀ (Y : SmoothRep.{0,uG,max uI uG uV} ℂ E.M)
        (f : (normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed).obj Y),
      (∀ y : G, Induction.eval E.Q (inducingRepresentation E.dec E.closed Y) f y ≠ 0 →
        ∃ q ∈ E.Q, ∃ u ∈ U K, y = q * u) →
      ∃ v : Y, SmoothRep.hom (η.app Y) v = Jacquet.Localization.mk
        ((normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed).obj Y).representation (U K) 1 f)
    (hUc : Jacquet.Localization.IsLimitOfCompactSubgroups (U I))
    (hcover : IsBruhatCover T (P ∅) (P I))
    (hsurj : ∀ k, k + 1 = d₀ → ∀ i, i₀ < i → i < (Support.rankOrderedList cs.length).length →
      Function.Surjective (gradedDifferential.{uI,uG,max uI uV} P M U h hc hδ hP hU T cs A I i k))
    (hsupport : ∀ m : Group.RelativeWeyl.normalizer T, QuotientGroup.mk m = longestRep cs I →
      SurvivingSupportHypotheses P T cs I (s₀).val i₀ (m : G)) :
    Function.Surjective (SmoothRep.hom
      ((E.innerCellMap.{uI,uG,uV} d (hc K) η hQ r hr (Fintype.card ι - I.card)).app A)) := by
  have hcard := congrArg Finset.card he
  rw [card_map, card_univ, card_associatedSubset] at hcard
  have hd : d₀ = Fintype.card κ - Fintype.card ι + (Fintype.card ι - I.card) := by
    unfold Complex.terminalDegree
    have := card_le_card hIK
    have := K.card_le_univ
    omega
  have ht : univ \ (s₀).val ⊆ univ.map E.e := by
    rw [univ_sdiff_associatedCoordinate, he]
    exact associatedSubset_mono cs hIK
  refine E.innerCellMap_surjective_of_section.{uI,uG,uV} d (hc K) η hQ r hr hη A hV hw
    _ _ hd s₀ ht ?_
  intro a
  let m := nestedLongestLift M cs hM hIK n hn
  obtain ⟨F, hF, ha⟩ := exists_surviving_section.{uI,uG,uV} P M U h hc hδ hP hU A I T cs
    hUc hcover hsurj (m.val : G) (hsupport m.val m.property.1)
    (mk ((terminal.{uI,uG,uV} D₀ d₀).obj A).representation (U I) 1 a)
  refine ⟨F, ?_, ha⟩
  intro g hg
  exact nestedCell_subset cs P hP hIK d E.dec.levi_le E.n (m.val : G) hconj
    (by rw [hen]; exact hMK m.property.2) (hF g hg)

end Langlands.Aubert.General.FaceStage
