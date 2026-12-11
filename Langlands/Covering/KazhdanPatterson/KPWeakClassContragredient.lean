import Langlands.Covering.KazhdanPatterson.KPSegmentWeakClassDuality
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordUniqueness
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHeadJacquetWords
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualOrdering
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Smooth duals of weak classes -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u uA uG uV

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {A : Type uA} [CommGroup A] {G : Type uG} [Group G] [TopologicalSpace G] {r : ℕ}
  (ι : A →* G) (p : G →* GeneralLinear r F) (hp : Continuous p) (hpι : ∀ a, p (ι a) = 1)
  (n : ℕ) (hn : (n : F) ≠ 0)

/-- Weak equivalence of genuine representations only depends on the underlying smooth
representations: it can be read off for any coefficient characters for which the
representations are genuine. -/
theorem isKPWeaklyEquivalent_of_objIso {ε ε' : FaithfulCoefficientCharacter A}
    {X Y : GenuineSmoothRep.{uA, uG, uV} ι ε} {X' Y' : GenuineSmoothRep.{uA, uG, uV} ι ε'}
    (eX : X.obj ≅ X'.obj) (eY : Y.obj ≅ Y'.obj)
    (h : IsKPWeaklyEquivalent ι p hp hpι n hn ε' X' Y') :
    IsKPWeaklyEquivalent ι p hp hpι n hn ε X Y := by
  obtain ⟨χ, hχ, ⟨e⟩⟩ := h
  refine ⟨χ, hχ, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  exact (SmoothRep.twistFunctor (kpDeterminantCharacter p χ)
      (isOpen_ker_kpDeterminantCharacter p hp n hn χ hχ)).mapIso eX ≪≫
    (ObjectProperty.ι _).mapIso e ≪≫ eY.symm

end Transport

section KP

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c)

/-- An irreducible genuine representation of the cover of `GL_s(F)` is admissible. -/
theorem kpGenuine_isAdmissible_of_isIrreducible' (hn : (n : F) ≠ 0) {s : ℕ}
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (hπ : letI := (D s).topology; π.obj.IsIrreducible) :
    letI := (D s).topology; π.obj.IsAdmissible := by
  let _ := (D s).topology
  let _ := (D s).isTopologicalGroup
  let wh := kpWholeLeviEquiv (𝒢 s) (D s)
  have hV := (smoothPullback_isIrreducible_iff wh π.obj).mpr hπ
  exact (isAdmissible_comp_continuousMulEquiv_iff π.obj.representation wh).mp
    (kpStandardLevi_isAdmissible_of_isIrreducible (𝒢 s) (D s) hn kpLeviCuspidalTheory
      Finset.univ _ hV)

/-- The smooth dual of an irreducible genuine representation of the cover of `GL_s(F)` is
irreducible. -/
theorem kpGenuine_contragredient_isIrreducible (hn : (n : F) ≠ 0) {s : ℕ}
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (hπ : letI := (D s).topology; π.obj.IsIrreducible) :
    letI := (D s).topology
    letI := (D s).isTopologicalGroup
    π.contragredient.obj.IsIrreducible := by
  let _ := (D s).topology
  let _ := (D s).isTopologicalGroup
  exact (SmoothRep.isIrreducible_contragredient_iff (kpCover_compactOpenCofinal (𝒢 s) (D s))
    π.obj (kpGenuine_isAdmissible_of_isIrreducible' hn π hπ)).mpr hπ

/-- The weak class of the smooth duals of the representations in a weak class, for the inverse
coefficient character. -/
def KPWeakClass.contragredient (x : KPWeakClass hn K H c D ε) :
    KPWeakClass hn K H c D ε.inverse :=
  letI := (D x.1).topology
  letI := (D x.1).isTopologicalGroup
  kpWeakClassOf hn K H c D ε.inverse (Quotient.out x.2).1.contragredient
    (kpGenuine_contragredient_isIrreducible hn (Quotient.out x.2).1 (Quotient.out x.2).2)

/-- The dual of the weak class of `π` is the weak class of the smooth dual of `π`. -/
theorem KPWeakClass.contragredient_kpWeakClassOf {s : ℕ}
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (hπ : letI := (D s).topology; π.obj.IsIrreducible)
    (hπ' : letI := (D s).topology; letI := (D s).isTopologicalGroup
      π.contragredient.obj.IsIrreducible) :
    (kpWeakClassOf hn K H c D ε π hπ).contragredient =
      (letI := (D s).topology; letI := (D s).isTopologicalGroup
        kpWeakClassOf hn K H c D ε.inverse π.contragredient hπ') := by
  let _ := (D s).topology
  let _ := (D s).isTopologicalGroup
  let S := kpWeakEquivalenceSetoid (inl (𝒢 s)) (projection (𝒢 s))
    (D s).continuous_projection (projection_inl (𝒢 s)) n hn ε
  let x : KPIrreducibleGenuineRep (inl (𝒢 s)) ε := ⟨π, hπ⟩
  have hrel := Quotient.mk_out (s := S) x
  exact kpWeakClassOf_contragredient_eq (Quotient.out (Quotient.mk S x)).2 hπ _ hπ'
    ((kpWeakClassOf_eq_iff _ hπ).mpr hrel)

/-- Passing to smooth duals is injective on weak classes. -/
theorem KPWeakClass.contragredient_injective :
    Function.Injective
      (KPWeakClass.contragredient (hn := hn) (K := K) (H := H) (c := c) (D := D) (ε := ε)) := by
  rintro ⟨s, x⟩ ⟨t, y⟩ h
  have hst : s = t := congrArg Sigma.fst h
  subst hst
  let _ := (D s).topology
  let _ := (D s).isTopologicalGroup
  let X := Quotient.out x
  let Y := Quotient.out y
  have hw := (kpWeakClassOf_eq_iff _ _).mp h
  have hw' := IsKPWeaklyEquivalent.contragredient _ _ _ _ _ hn hw
  have hG := kpCover_compactOpenCofinal (𝒢 s) (D s)
  have hXY : IsKPWeaklyEquivalent (inl (𝒢 s)) (projection (𝒢 s)) (D s).continuous_projection
      (projection_inl (𝒢 s)) n hn ε X.1 Y.1 :=
    isKPWeaklyEquivalent_of_objIso _ _ _ _ _ hn
      (SmoothRep.bidualIso hG X.1.obj (kpGenuine_isAdmissible_of_isIrreducible' hn X.1 X.2))
      (SmoothRep.bidualIso hG Y.1.obj (kpGenuine_isAdmissible_of_isIrreducible' hn Y.1 Y.2)) hw'
  have hxy : x = y := by
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact Quotient.sound hXY
  rw [hxy]

namespace KPCuspidalSegment

/-- At the reversed index, the member class of the dual segment is the dual of the member
class. -/
theorem contragredient_memberWeakClass_rev (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (i : Fin Δ.val.length) :
    Δ.contragredient.memberWeakClass i.rev = (Δ.memberWeakClass i).contragredient := by
  let _ := (D Δ.val.rank).topology
  let _ := (D Δ.val.rank).isTopologicalGroup
  have hi := KPSegment.member_isIrreducible Δ.val i Δ.property.1.1
  have h₂ := KPSegment.member_isIrreducible Δ.contragredient.val i.rev
    Δ.contragredient.property.1.1
  have hv := kpGenuine_isIrreducible_of_iso (KPSegment.memberContragredientIso Δ.val i).symm h₂
  exact ((KPWeakClass.contragredient_kpWeakClassOf _ hi hv).trans
    (kpWeakClassOf_eq_of_iso hv h₂ (KPSegment.memberContragredientIso Δ.val i))).symm

/-- The word of the dual segment is the reversed image of the word under duality of weak
classes. -/
theorem weakWord_contragredient (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.contragredient.weakWord = (Δ.weakWord.map KPWeakClass.contragredient).reverse := by
  have hl : Δ.contragredient.val.length = Δ.val.length := rfl
  apply List.ext_getElem
  · simp only [weakWord, List.length_ofFn, List.length_reverse, List.length_map, hl]
  · intro k h₁ h₂
    have hk : k < Δ.val.length := by
      simpa only [weakWord, List.length_ofFn, hl] using h₁
    let i : Fin Δ.val.length := ⟨Δ.val.length - 1 - k, by omega⟩
    have hrev : (i.rev : ℕ) = k := by
      simp only [Fin.val_rev, i]
      omega
    have h := Δ.contragredient_memberWeakClass_rev i
    rw [hrev] at h
    simp only [weakWord, List.getElem_ofFn, List.getElem_reverse, List.getElem_map,
      List.length_map, List.length_ofFn]
    exact h

/-- The decreasing word is the reversed increasing word. -/
theorem weakWordDown_eq_reverse (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.weakWordDown = Δ.weakWord.reverse := by
  apply List.ext_getElem
  · simp only [weakWordDown, weakWord, List.length_ofFn, List.length_reverse]
  · intro k h₁ h₂
    simp only [weakWordDown, weakWord, List.getElem_ofFn, List.getElem_reverse,
      List.length_ofFn]

/-- The decreasing word of the dual segment is the reversed image of the decreasing word. -/
theorem weakWordDown_contragredient (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.contragredient.weakWordDown =
      (Δ.weakWordDown.map KPWeakClass.contragredient).reverse := by
  rw [weakWordDown_eq_reverse, weakWordDown_eq_reverse, weakWord_contragredient,
    List.reverse_reverse, List.map_reverse, List.reverse_reverse]

end KPCuspidalSegment

namespace KPMultisegmentOrdering

variable {r : ℕ}

/-- Reindexing by `Fin.rev` reverses a list given by `List.ofFn`. -/
theorem ofFn_rev {α : Type*} {m : ℕ} (f : Fin m → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_reverse]
  · intro k h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    simp only [List.length_ofFn] at h₁
    omega

/-- The segment words of the pointwise dual ordering. -/
theorem segmentWords_contragredient (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.contragredient.segmentWords =
      d.segmentWords.map fun w => (w.map KPWeakClass.contragredient).reverse := by
  simp only [segmentWords, List.map_ofFn, Function.comp_def]
  exact congrArg List.ofFn (funext fun i => (d.segments i).weakWord_contragredient)

/-- The segment words of the reversed dual ordering. -/
theorem segmentWords_contragredientReverse
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.contragredientReverse.segmentWords = d.contragredient.segmentWords.reverse := by
  exact ofFn_rev (fun i => (d.segments i).contragredient.weakWord)

/-- The decreasing words of the pointwise dual ordering. -/
theorem headSegmentWords_contragredient (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.contragredient.headSegmentWords =
      d.headSegmentWords.map fun w => (w.map KPWeakClass.contragredient).reverse := by
  simp only [headSegmentWords, List.map_ofFn, Function.comp_def]
  exact congrArg List.ofFn (funext fun i => (d.segments i).weakWordDown_contragredient)

/-- The decreasing words of the reversed dual ordering. -/
theorem headSegmentWords_contragredientReverse
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.contragredientReverse.headSegmentWords = d.contragredient.headSegmentWords.reverse := by
  exact ofFn_rev (fun i => (d.segments i).contragredient.weakWordDown)

/-- The decreasing words are the reversed segment words. -/
theorem headSegmentWords_eq_map_reverse
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.headSegmentWords = d.segmentWords.map List.reverse := by
  simp only [headSegmentWords, segmentWords, List.map_ofFn, Function.comp_def]
  exact congrArg List.ofFn (funext fun i => (d.segments i).weakWordDown_eq_reverse)

end KPMultisegmentOrdering

end KP

end Langlands.KazhdanPatterson
