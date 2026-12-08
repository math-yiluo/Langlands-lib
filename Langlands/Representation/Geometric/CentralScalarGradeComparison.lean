import Langlands.Representation.Category.SubquotientLengthTwo
import Langlands.Representation.Exponents.WeylBranchMultiplicityExtraction
import Langlands.Representation.Filtration.ExactConstituentExtraction
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof
import Langlands.Representation.Smooth.ConstituentSupport

/-! # A single irreducible grade with a prescribed scalar -/

noncomputable section

namespace Langlands

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]

namespace SmoothRep

/-- Scalar action on a smooth representation descends to an actual subquotient. -/
theorem IsSubquotient.scalar_action {A W : SmoothRep.{0, uG, uV} ℂ G}
    (hW : W.IsSubquotient A) {z : G} {c : ℂ}
    (hA : ∀ a : A, A.representation z a = c • a) (w : W) :
    W.representation z w = c • w := by
  obtain ⟨S, i, q, hi, hq⟩ := isSubquotient_iff_exists.mp hW
  obtain ⟨v, rfl⟩ := hq w
  have hS : S.representation z v = c • v := by
    apply hi
    rw [(hom i).isIntertwining, map_smul, hA]
  rw [← (hom q).isIntertwining, hS, map_smul]

end SmoothRep

namespace ObjectRepFiltration

variable {A : SmoothRep.{0, uG, uV} ℂ G} {r : ℕ}

/-- The selected grade is irreducible and `z` acts on it by `c`. All other grades exclude
irreducible subquotients on which `z` acts by that same scalar. -/
def HasSingleScalarGrade (s : ObjectRepFiltration A.obj r) (z : G) (c : ℂ) (i : Fin r) : Prop :=
  (s.smoothGradedObject i).IsIrreducible ∧
    (∀ v : s.smoothGradedObject i, (s.smoothGradedObject i).representation z v = c • v) ∧
    ∀ j : Fin r, j ≠ i → ∀ D : SmoothRep.{0, uG, uV} ℂ G, D.IsIrreducible →
      D.IsSubquotient (s.smoothGradedObject j) → ¬ ∀ v : D, D.representation z v = c • v

open SmoothRep.IrreducibleGrothendieckProof in
/-- A nonzero scalar subquotient of a finite-length filtered representation with a single
irreducible grade for that scalar is irreducible. -/
theorem isIrreducible_of_scalar_subquotient {s : ObjectRepFiltration A.obj r}
    {z : G} {c : ℂ} {i : Fin r} (hs : s.HasSingleScalarGrade z c i)
    (hA : A.HasFiniteLength) {W : SmoothRep.{0, uG, uV} ℂ G} [Nontrivial W]
    (hW : W.IsSubquotient A) (hWscalar : ∀ w : W, W.representation z w = c • w) :
    W.IsIrreducible := by
  classical
  let X := s.smoothGradedObject i
  let M : SmoothRep.FiniteLengthObject ℂ G := ⟨A, hA⟩
  let m := compositionMultiplicity M X
  have hm := compositionMultiplicity_witness M X
  obtain ⟨counts, hcounts, hsum⟩ := WeylBranchPieces.grade_multiplicities s hm
  have hzero (j : Fin r) (hj : j ≠ i) : counts j = 0 := by
    refine Nat.eq_zero_of_not_pos fun hpos => hs.2.2 j hj X hs.1 ?_ hs.2.1
    let Xj := s.smoothGradedObject j
    let Mj : SmoothRep.FiniteLengthObject ℂ G :=
      ⟨Xj, SmoothRep.hasFiniteLength_of_isSubquotient hA (s.smoothGradedObject_isSubquotient j)⟩
    have heq := (hcounts j).unique (compositionMultiplicity_witness Mj X)
    exact (SmoothRep.compositionMultiplicity_pos_iff_isSubquotient Mj X hs.1).mp (heq ▸ hpos)
  have hone : counts i = 1 :=
    ((irreducibleMultiplicity.2 ℂ G X.obj X.obj hs.1 1).mpr
      (Or.inl ⟨⟨Representation.Equiv.refl _⟩, rfl⟩) |>.unique (hcounts i)).symm
  have hM : m = 1 := by
    change compositionMultiplicity M X = 1
    rw [← hsum, Finset.sum_eq_single i (fun j _ hj => hzero j hj) (by simp), hone]
  have hWfin := SmoothRep.hasFiniteLength_of_isSubquotient hA hW
  obtain ⟨k, t, ht⟩ := MultiplicityAdditivityProof.exists_series hWfin
  have hEq (j : Fin k) : Nonempty ((t.gradedRepresentation j).ρ.Equiv X.representation) := by
    let T := t.smoothGradedObject j
    have hTW : T.IsSubquotient W := t.smoothGradedObject_isSubquotient j
    have hTA : T.IsSubquotient A := smoothSubquotientTransitivity ℂ G A W T hTW hW
    obtain ⟨l, hl⟩ := s.exists_smoothGradedObject_subquotient (ht j) hTA
    have hli : l = i := by
      by_contra hne
      exact hs.2.2 l hne T (ht j) hl (hTW.scalar_action hWscalar)
    subst l
    obtain ⟨e⟩ := SmoothRep.nonempty_iso_of_isSubquotient_of_isIrreducible hs.1 (ht j) hl
    exact ⟨SmoothRep.equivOfIso e⟩
  have hcountW : HasJordanHolderMultiplicity W.obj X.obj k := by
    refine ⟨k, t, ht, ?_⟩
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hEq)).trans (Nat.card_fin k)
  obtain ⟨S, f, q, hf, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hW
  let MS : SmoothRep.FiniteLengthObject ℂ G :=
    ⟨S, SmoothRep.hasFiniteLength_of_isSubquotient hA
      (SmoothRep.IsSubrepresentation.isSubquotient ⟨f, hf⟩)⟩
  have hS := compositionMultiplicity_witness MS X
  have hle₁ := jordanHolderSurjectiveMonotonicity ℂ G S.obj W.obj X.obj
    (SmoothRep.hom q) hq _ _ hS hcountW
  have hle₂ := jordanHolderInjectiveMonotonicity ℂ G S.obj A.obj X.obj
    (SmoothRep.hom f) hf _ _ hS hm
  have hk : k ≤ 1 := (hle₁.trans hle₂).trans_eq hM
  have hkpos : 0 < k := by
    have hpos : 0 < repLength W.representation := repLength_pos_iff.mpr inferInstance
    rw [repLength_eq_of_hasSimpleFactors t ht] at hpos
    exact_mod_cast hpos
  exact repLength_eq_one_iff.mp (by rw [repLength_eq_of_hasSimpleFactors t ht, show k = 1 by omega]; rfl)

end ObjectRepFiltration

end Langlands
