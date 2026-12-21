import Langlands.Representation.Induction.CompactQuotientCutoff
import Langlands.Representation.Aubert.General.FirstAdjointness
import Langlands.Representation.Aubert.General.Naturality

/-! # Localized orbit sections in the terms of the Aubert complex -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
open CategoryTheory

universe uG uV uI uX

namespace Langlands.Induction

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A clopen region of the left coset space. -/
abbrev Region (P : Subgroup G) := {C : Set (LeftQuotient P) // IsClopen C}

variable {P Q : Subgroup G}

/-- Pull a clopen set back to the finer coset space. -/
def Region.pull (h : Q ≤ P) (C : Region P) : Region Q := by
  let q : LeftQuotient Q → LeftQuotient P := Quotient.map' id (by
    intro a b hab
    exact QuotientGroup.rightRel_apply.mpr (h (QuotientGroup.rightRel_apply.mp hab)))
  refine ⟨q ⁻¹' C.val, ?_⟩
  apply (isQuotientMap_quotient_mk' (s := QuotientGroup.rightRel Q)).isClopen_preimage.mp
  exact (isQuotientMap_quotient_mk' (s := QuotientGroup.rightRel P)).isClopen_preimage.mpr C.property

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ P V)
  [CompactSpace (LeftQuotient P)]

/-- Cut a smooth induced function down to a clopen region. -/
def localizeSection (C : Region P) (f : SmoothFunctions P σ) : SmoothFunctions P σ :=
  smoothQuotientCutoff P σ C.val C.property.1.isCompact C.property.2 f

@[simp] theorem eval_localizeSection (C : Region P) (f : SmoothFunctions P σ) (g : G) :
    eval P σ (localizeSection σ C f) g = if quotientMap P g ∈ C.val then eval P σ f g else 0 := rfl

/-- A family spanning each fiber by evaluation gives generators by cutting up
its members over clopen sets. Here evaluation is assumed surjective. -/
theorem localizeSection_induction {X : Type uX} (a : X → SmoothFunctions P σ)
    (ha : ∀ g : G, Function.Surjective (fun x => eval P σ (a x) g))
    (D : SmoothFunctions P σ → Prop) (hz : D 0)
    (hadd : ∀ f f', D f → D f' → D (f + f'))
    (hd : ∀ (C : Region P) x, D (localizeSection σ C (a x)))
    (f : SmoothFunctions P σ) : D f := by
  let S (x : X) := (quotientSupport P (eval P σ (f - a x)))ᶜ
  have mem (x : X) (g : G) : quotientMap P g ∈ S x ↔ eval P σ f g = eval P σ (a x) g := by
    change g ∈ (quotientMap P ⁻¹' quotientSupport P (eval P σ (f - a x)))ᶜ ↔ _
    rw [quotientMap_preimage_quotientSupport]
    change ¬ (eval P σ f g - eval P σ (a x) g ≠ 0) ↔ _
    simp only [not_not, sub_eq_zero]
  have hs (x : X) : IsClopen (S x) := by
    apply (isQuotientMap_quotient_mk' (s := QuotientGroup.rightRel P)).isClopen_preimage.mp
    change IsClopen ((quotientMap P ⁻¹' quotientSupport P (eval P σ (f - a x)))ᶜ)
    rw [quotientMap_preimage_quotientSupport]
    simpa only [Function.support, Set.compl_ofPred, not_not] using
      (eval_isLocallyConstant P σ (f - a x)).isClopen_fiber 0
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover S (fun x => (hs x).2) (by
    intro y _
    induction y using Quotient.inductionOn with
    | h g =>
      obtain ⟨x, hx⟩ := ha g (eval P σ f g)
      exact Set.mem_iUnion.mpr ⟨x, (mem x g).mpr hx.symm⟩)
  have aux (t : Finset X) (C : Region P) (hc : ∀ y ∈ C.val, ∃ x ∈ t, y ∈ S x) :
      D (localizeSection σ C f) := by
    induction t using Finset.induction_on generalizing C with
    | empty =>
      have he : localizeSection σ C f = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        funext g
        have h : quotientMap P g ∉ C.val := by simpa using hc (quotientMap P g)
        change eval P σ (localizeSection σ C f) g = 0
        simp only [eval_localizeSection, ite_eq_right h]
      rwa [he]
    | @insert x t _ ih =>
      let A : Region P := ⟨C.val ∩ S x, C.property.inter (hs x)⟩
      let B : Region P := ⟨C.val \ S x, C.property.diff (hs x)⟩
      have hb : D (localizeSection σ B f) := by
        apply ih
        intro y hy
        obtain ⟨z, hz', hzy⟩ := hc y hy.1
        rcases Finset.mem_insert.mp hz' with rfl | hz'
        · exact (hy.2 hzy).elim
        · exact ⟨z, hz', hzy⟩
      have he : localizeSection σ C f = localizeSection σ A (a x) + localizeSection σ B f := by
        apply Subtype.ext
        apply Subtype.ext
        funext g
        change eval P σ (localizeSection σ C f) g = eval P σ (localizeSection σ A (a x)) g +
          eval P σ (localizeSection σ B f) g
        simp only [eval_localizeSection, A, B, Set.mem_inter_iff, Set.mem_sdiff]
        by_cases hg : quotientMap P g ∈ S x
        · simp only [hg, (mem x g).mp hg, and_true, not_true, and_false, ite_false, add_zero]
        · simp only [hg, and_false, not_false_eq_true, and_true, ite_false, zero_add]
      rw [he]
      exact hadd _ _ (hd A x) hb
  have h := aux t ⟨Set.univ, isClopen_univ⟩ (by
    intro y hy
    simpa only [Set.mem_iUnion, exists_prop] using ht hy)
  have he : localizeSection σ ⟨Set.univ, isClopen_univ⟩ f = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change eval P σ (localizeSection σ ⟨Set.univ, isClopen_univ⟩ f) g = eval P σ f g
    simp
  rwa [he] at h

end Langlands.Induction

namespace Langlands.Aubert.General
open Induction Jacquet.Localization
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

section Term
variable {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G)) (hδ : IsUnimodularModulus U hU)
  [CompactSpace (LeftQuotient P)] (A : SmoothRep.{0,uG,max uG uV} ℂ G)

/-- The orbit function of `x`, restricted to a clopen set of cosets. -/
def orbitSection (C : Region P) (x : A) : (inductionJacquetFunctor.{uG,uV} h hU).obj A :=
  localizeSection (inducingRepresentation h hU ((jacquetFunctor h hU).obj A)) C
    ((FirstAdjointness.equiv h hU hδ A ((jacquetFunctor h hU).obj A)).symm
      (Representation.IntertwiningMap.id _) x)

theorem orbitSection_eval (C : Region P) (x : A) (g : G) :
    eval P (inducingRepresentation h hU ((jacquetFunctor h hU).obj A)) (orbitSection.{uG,uV} h hU hδ A C x) g =
      if quotientMap P g ∈ C.val then mk A.representation U 1 (A.representation g x) else 0 := rfl

theorem orbitSection_induction (D : (inductionJacquetFunctor.{uG,uV} h hU).obj A → Prop) (hz : D 0)
    (hadd : ∀ f f', D f → D f' → D (f + f')) (hd : ∀ C x, D (orbitSection.{uG,uV} h hU hδ A C x))
    (f : (inductionJacquetFunctor.{uG,uV} h hU).obj A) : D f := by
  refine localizeSection_induction (inducingRepresentation h hU ((jacquetFunctor h hU).obj A))
    (fun x : A => (FirstAdjointness.equiv h hU hδ A ((jacquetFunctor h hU).obj A)).symm
      (Representation.IntertwiningMap.id _) x) ?_ D hz hadd hd f
  intro g y
  obtain ⟨x, rfl⟩ := mk_surjective A.representation U 1 y
  refine ⟨A.representation g⁻¹ x, ?_⟩
  change mk A.representation U 1 (A.representation g (A.representation g⁻¹ x)) = _
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem orbitSection_natural {B : SmoothRep.{0,uG,max uG uV} ℂ G} (φ : A ⟶ B)
    (C : Region P) (x : A) :
    SmoothRep.hom ((inductionJacquetFunctor.{uG,uV} h hU).map φ) (orbitSection.{uG,uV} h hU hδ A C x) =
      orbitSection.{uG,uV} h hU hδ B C (SmoothRep.hom φ x) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change SmoothRep.hom ((jacquetFunctor h hU).map φ)
      (eval P (inducingRepresentation h hU ((jacquetFunctor h hU).obj A))
        (orbitSection.{uG,uV} h hU hδ A C x) g) =
    eval P (inducingRepresentation h hU ((jacquetFunctor h hU).obj B))
      (orbitSection.{uG,uV} h hU hδ B C (SmoothRep.hom φ x)) g
  rw [orbitSection_eval, orbitSection_eval]
  split
  · change mk B.representation U 1 (SmoothRep.hom φ (A.representation g x)) = _
    rw [Representation.IntertwiningMap.isIntertwining]
  · exact map_zero _

end Term

namespace Complex
variable {ι : Type uI} [LinearOrder ι] (P M U : Finset ι → Subgroup G)
  (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
  (hclosed : ∀ s, IsClosed (U s : Set G))
  (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s)) (hP : Antitone P) (hU : Monotone U)
  [∀ s, CompactSpace (LeftQuotient (P s))]

omit [LinearOrder ι] in
/-- The transition restricts the same orbit section to the preimage region. -/
theorem transition_orbitSection (A : SmoothRep.{0,uG,max uG uV} ℂ G) {s t : Finset ι}
    (hst : s ⊆ t) (C : Region (P s)) (x : A) :
    transition P M U h hclosed hδ hP hU A hst
        (orbitSection (h s) (hclosed s) (hδ s) A C x) =
      orbitSection (h t) (hclosed t) (hδ t) A (Region.pull (hP hst) C) x := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change eval (P t) (inducingRepresentation (h t) (hclosed t) ((jacquetFunctor (h t) (hclosed t)).obj A))
    (transition P M U h hclosed hδ hP hU A hst
      (orbitSection (h s) (hclosed s) (hδ s) A C x)) g =
    eval (P t) (inducingRepresentation (h t) (hclosed t) ((jacquetFunctor (h t) (hclosed t)).obj A))
      (orbitSection (h t) (hclosed t) (hδ t) A (Region.pull (hP hst) C) x) g
  change transitionLinear (U s) (U t) (hU hst) 1 1 (fun _ => rfl) A.representation
    (if quotientMap (P s) g ∈ C.val then mk A.representation (U s) 1 (A.representation g x) else 0) =
    if quotientMap (P s) g ∈ C.val then mk A.representation (U t) 1 (A.representation g x) else 0
  split
  · rfl
  · exact map_zero _

end Complex
end Langlands.Aubert.General
