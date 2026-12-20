import Langlands.Representation.Aubert.General.BlockAssembly
import Langlands.Representation.Aubert.General.SharpAction
import Langlands.Representation.Aubert.General.SupportCategorySums
import Langlands.Representation.Aubert.General.SupportCategoryStatements
import Langlands.Representation.Category.SpanningDisjointCoproduct

/-! # The sharp functor assembled by association classes -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open CategoryTheory
open scoped Classical
universe uI uG uV

namespace Langlands.Aubert.General

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {ι : Type uI}
  (P M U : Finset ι → Subgroup G)
  (h : ∀ I, IsSemidirectDecomposition (P I) (M I) (U I))
  (hc : ∀ I, IsClosed (U I : Set G))

section Decomposition

variable (hM : ∀ I, IsClosed (M I : Set G))
  (hL : ∀ (I : Finset ι) (K : Finset I),
    IsSemidirectDecomposition ((P (leviIndex I K)).subgroupOf (M I))
      ((M (leviIndex I K)).subgroupOf (M I)) ((U (leviIndex I K)).subgroupOf (M I)))
  (R : Finset ι → Finset ι → G → Prop)

/-- The support property as a family of full subcategories of the smooth category. -/
def supportProperty (I : Finset ι) : ObjectProperty (SmoothRep.{0,uG,max uG uV} ℂ G) :=
  IsInSupportCategory P M U h hc R I (hM I) (hL I)

local notation "S" => supportProperty P M U h hc hM hL R

/-- The decomposition indexed by subsets gives a category decomposition indexed by
association classes once supports are invariant and separate irreducibles. -/
theorem supportProperty_decomposition (r : Setoid (Finset ι))
    (hd : SupportCategoryDecompositionTarget.{uI,uG,uV} P M U h hc hM hL R)
    (hinv : ∀ I J, r.r I J → ∀ X : SmoothRep.{0,uG,max uG uV} ℂ G, S I X → S J X)
    (hsep : ∀ I J (X : SmoothRep.{0,uG,max uG uV} ℂ G),
      X.IsIrreducible → S I X → S J X → r.r I J) :
    Renard.IsCategoryDecomposition
      (fun q : Quotient r => supportProperty.{uI,uG,uV} P M U h hc hM hL R q.out) := by
  have disj (i j : Quotient r) (hne : i ≠ j) (D : SmoothRep.{0,uG,max uG uV} ℂ G)
      (hD : D.IsIrreducible) (hi : S i.out D) (hj : S j.out D) : False := by
    have e : Quotient.mk r i.out = Quotient.mk r j.out := Quotient.sound (hsep _ _ D hD hi hj)
    exact hne (by simpa only [Quotient.out_eq] using e)
  constructor
  · intro X
    let W := fun q : Quotient r => supportSubrepresentationSum P M U h hc R q.out
      (hM q.out) (hL q.out) X
    have hw (q : Quotient r) : S q.out (SmoothRep.subrepresentation X (W q)) :=
      isInSupportCategory_supportSubrepresentationSum
    refine ⟨fun q => SmoothRep.subrepresentation X (W q), fun q => SmoothRep.subtype X (W q),
      hw, ⟨SmoothRep.invariantSubspaceCofanIsColimit W ?_ ?_⟩⟩
    · let : DecidableEq (Finset ι) := Classical.decEq _
      obtain ⟨V, hV, hsum⟩ := hd X
      have htop := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hsum).2
      apply top_unique
      change (⊤ : Submodule ℂ X) ≤ (⨆ q, W q).toSubmodule
      rw [Langlands.Subrepresentation.toSubmodule_iSup, ← htop]
      apply iSup_le
      intro I
      let q := Quotient.mk r I
      have herr : r.r q.out I := Quotient.exact (Quotient.out_eq q)
      have hle : V I ≤ W q := le_supportSubrepresentationSum
        (hinv I q.out (r.iseqv.symm herr) _ (hV I))
      exact le_iSup_of_le q hle
    · intro i j hne D hD hi hj
      exact disj i j hne D hD (IsInSupportCategory.of_isSubquotient (hw i) hi)
        (IsInSupportCategory.of_isSubquotient (hw j) hj)
  · intro i j hne X Y hX hY f
    exact SmoothRep.hom_eq_zero_of_no_common_irreducibleSubquotient (fun D hD hi hj =>
      disj i j hne D hD (IsInSupportCategory.of_isSubquotient hX hi)
        (IsInSupportCategory.of_isSubquotient hY hj)) f

end Decomposition

namespace StandardComplex

variable [Fintype ι] [LinearOrder ι]
  (hδ : ∀ s, IsUnimodularModulus (U s) (hc s))
  (hP : Monotone P) (hU : Antitone U)
  (S : Finset ι → ObjectProperty (SmoothRep.{0,uG,max uI uG uV} ℂ G))
  (r : Setoid (Finset ι))
  (hd : Renard.IsCategoryDecomposition (fun q : Quotient r => S q.out))

/-- The endofunctor formed from the sharp functors on the respective support blocks. -/
def assembledSharp : SmoothRep.{0,uG,max uI uG uV} ℂ G ⥤ SmoothRep.{0,uG,max uI uG uV} ℂ G :=
  SmoothRep.blockAssembly.{uG,uI,max uG uV} hd (fun q => sharpFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU q.out)

local notation "F" => assembledSharp P M U h hc hδ hP hU S r hd

instance assembledSharp_additive : (F).Additive := by
  unfold assembledSharp sharpFunctor Complex.sharpFunctor
  infer_instance

instance assembledSharp_linear : (F).Linear ℂ := by
  unfold assembledSharp sharpFunctor Complex.sharpFunctor
  infer_instance

variable (hfl : ∀ I, ParabolicFiniteLength.{uG,max uI uG uV} (h I) (hc I))

include hfl in
theorem assembledSharp_preservesFiniteLength : SmoothRep.PreservesFiniteLength F :=
  SmoothRep.blockAssembly_preservesFiniteLength.{uG,uI,max uG uV} hd _
    (fun q => sharpFunctor_preservesFiniteLength.{uI,uG,max uI uV} P M U h hc hδ hP hU hfl q.out)

include hfl in
theorem assembledSharp_preservesShortExact
    (he : ∀ I X, S I X → IsExactBeforeTerminal.{uI,uG,max uI uV} P M U h hc hδ hP hU X I) :
    SmoothRep.PreservesFiniteLengthShortExact F :=
  SmoothRep.blockAssembly_preservesShortExact.{uG,uI,max uG uV} hd _
    (fun q {_ _ _} f g hX hY hZ hfg hsup => sharpFunctor_map_isShortExact.{uI,uG,max uI uV} P M U h hc hδ hP hU hfl
      q.out f g hX hY hZ hfg (he q.out _ hsup))

variable (hinv : ∀ I J, r.r I J → ∀ X, S I X → S J X)
  (hcard : ∀ I J, r.r I J → I.card = J.card)

include hcard in
theorem sharpFunctor_eq_of_association {I J : Finset ι} (hIJ : r.r I J) :
    sharpFunctor.{uI,uG,uV} P M U h hc hδ hP hU I = sharpFunctor P M U h hc hδ hP hU J := by
  unfold sharpFunctor Complex.sharpFunctor Complex.terminalDegree
  rw [hcard I J hIJ]

/-- Comparison with the sharp functor at the supplied support index, which
need not be the chosen representative of its association class. -/
def assembledSharpIso (I : Finset ι) {X : SmoothRep.{0,uG,max uI uG uV} ℂ G} (hX : S I X) :
    (F).obj X ≅ (sharpFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU I).obj X := by
  let q := Quotient.mk r I
  have e : r.r q.out I := Quotient.exact (Quotient.out_eq q)
  let D : Quotient r → SmoothRep.{0,uG,max uI uG uV} ℂ G ⥤ SmoothRep.{0,uG,max uI uG uV} ℂ G :=
    fun j => sharpFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU j.out
  have : ∀ j, (D j).Additive := by
    intro j
    unfold D sharpFunctor Complex.sharpFunctor
    infer_instance
  exact SmoothRep.blockAssemblyIso.{uG,uI,max uG uV} q hd D (hinv I q.out (r.iseqv.symm e) X hX) ≪≫
    (eqToIso (sharpFunctor_eq_of_association.{uI,uG,max uI uV} P M U h hc hδ hP hU r hcard e)).app X

theorem assembledSharpIso_natural (I : Finset ι) {X Y : SmoothRep.{0,uG,max uI uG uV} ℂ G}
    (hX : S I X) (hY : S I Y) (f : X ⟶ Y) :
    (F).map f ≫ (assembledSharpIso P M U h hc hδ hP hU S r hd hinv hcard I hY).hom =
      (assembledSharpIso P M U h hc hδ hP hU S r hd hinv hcard I hX).hom ≫
        (sharpFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU I).map f := by
  unfold assembledSharpIso assembledSharp
  dsimp only [Iso.trans_hom, Iso.app_hom]
  rw [← Category.assoc, SmoothRep.blockAssemblyIso_natural, Category.assoc,
    NatTrans.naturality, Category.assoc]

include hinv hcard in
theorem assembledSharp_irreducible {X : SmoothRep.{0,uG,max uI uG uV} ℂ G}
    (I : Finset ι) (hX : S I X)
    (hirr : (sharpObject.{uI,uG,max uI uV} P M U h hc hδ hP hU X I).IsIrreducible) :
    ((F).obj X).IsIrreducible :=
  SmoothRep.isIrreducible_of_iso
    (assembledSharpIso P M U h hc hδ hP hU S r hd hinv hcard I hX).symm hirr

end StandardComplex
end Langlands.Aubert.General
