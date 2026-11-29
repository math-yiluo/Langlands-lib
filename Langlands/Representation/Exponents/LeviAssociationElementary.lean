import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationStatement
import Langlands.Representation.Filtration.CommonSubquotientProof
import Langlands.Representation.Category.IrreducibleSubquotientExistence
import Langlands.Representation.Filtration.SubquotientAlgebraProof

/-! # Elementary implications for represented cuspidal association -/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General.RepresentedParabolic

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {A B : SmoothRep.{0, uG, uV} ℂ G}

/-- A nonzero actual smooth morphism supplies a common irreducible actual
subquotient. No finite-length hypothesis is needed for this implication. -/
theorem exists_common_irreducible_subquotient_of_nonzeroHom
    (h : ∃ (f : A ⟶ B) (x : A), SmoothRep.hom f x ≠ 0) :
    ∃ D : SmoothRep.{0, uG, uV} ℂ G,
      D.IsIrreducible ∧ SmoothRep.IsSubquotient D A ∧ SmoothRep.IsSubquotient D B := by
  obtain ⟨f, x, hx⟩ := h
  let I := SmoothRep.image f
  have : Nontrivial I :=
    ⟨⟨⟨SmoothRep.hom f x, ⟨x, rfl⟩⟩, 0,
      fun h => hx (congrArg Subtype.val h)⟩⟩
  let q : A ⟶ I := SmoothRep.ofHom {
    toLinearMap := (SmoothRep.hom f).toLinearMap.rangeRestrict
    isIntertwining' g := by
      ext v
      exact Subtype.ext
        (Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) g v) }
  have hIA : SmoothRep.IsSubquotient I A :=
    SmoothRep.isSubquotient_iff_exists.mpr
      ⟨A, 𝟙 A, q, Function.injective_id, LinearMap.surjective_rangeRestrict _⟩
  have hIB : SmoothRep.IsSubquotient I B :=
    (SmoothRep.subrepresentation_isSubrepresentation (SmoothRep.hom f).range).isSubquotient
  obtain ⟨D, hD, hDI⟩ :=
    SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial I
  exact ⟨D, hD, smoothSubquotientTransitivity ℂ G A I D hDI hIA,
    smoothSubquotientTransitivity ℂ G B I D hDI hIB⟩

/-- Convert the published factor-matching bridge into the exact common-object
clause of represented cuspidal association. -/
theorem exists_common_irreducible_subquotient_of_sameFactors [Nontrivial A]
    (h : HaveSameJordanHolderFactors A.obj B.obj) :
    ∃ D : SmoothRep.{0, uG, uV} ℂ G,
      D.IsIrreducible ∧ SmoothRep.IsSubquotient D A ∧ SmoothRep.IsSubquotient D B := by
  obtain ⟨S, Q, S', Q', hD, ⟨e⟩⟩ := sameFactorsCommonSubquotient A B inferInstance h
  exact ⟨SmoothRep.subquotient A S Q, hD, ⟨S, Q, ⟨Iso.refl _⟩⟩,
    ⟨S', Q', ⟨SmoothRep.mkIso e⟩⟩⟩

/-- Assemble the four-way equivalence once the three substantive association
implications are supplied. Nonzeroness is the only elementary object premise. -/
theorem association_tfae_of_implications [Nontrivial A] (associated : Prop)
    (hHom : associated → ∃ (f : A ⟶ B) (x : A), SmoothRep.hom f x ≠ 0)
    (hFactors : associated → HaveSameJordanHolderFactors A.obj B.obj)
    (hAssociated : (∃ D : SmoothRep.{0, uG, uV} ℂ G,
      D.IsIrreducible ∧ SmoothRep.IsSubquotient D A ∧ SmoothRep.IsSubquotient D B) →
      associated) :
    List.TFAE [associated,
      ∃ (f : A ⟶ B) (x : A), SmoothRep.hom f x ≠ 0,
      HaveSameJordanHolderFactors A.obj B.obj,
      ∃ D : SmoothRep.{0, uG, uV} ℂ G,
        D.IsIrreducible ∧ SmoothRep.IsSubquotient D A ∧ SmoothRep.IsSubquotient D B] := by
  tfae_have 1 → 2 := hHom
  tfae_have 1 → 3 := hFactors
  tfae_have 2 → 4 := exists_common_irreducible_subquotient_of_nonzeroHom
  tfae_have 3 → 4 := exists_common_irreducible_subquotient_of_sameFactors
  tfae_have 4 → 1 := hAssociated
  tfae_finish

end Langlands.Aubert.General.RepresentedParabolic
