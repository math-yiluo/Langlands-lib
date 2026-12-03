import Langlands.Representation.Filtration.ExactFunctorMultiplicityOne
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof
import Langlands.Representation.Classification.MultiplicityOneConstituentProof
import Langlands.Representation.Classification.HeadDetectingCount
import Langlands.Representation.Classification.HeadTargetTransport

/-! # Strong endpoints from a multiplicity-one exact image -/

noncomputable section

namespace Langlands.Classification

open CategoryTheory SmoothRep

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]
  {A B D E : SmoothRep.{0, uG, uV} ℂ G}

private theorem simpleMultiplicityOne (hE : E.IsIrreducible)
    (e : Nonempty (E ≅ D)) : HasJordanHolderMultiplicity E.obj D.obj 1 := by
  obtain ⟨f⟩ := e
  exact (irreducibleMultiplicity.2 ℂ G E.obj D.obj hE 1).mpr
    (Or.inl ⟨⟨equivOfIso f⟩, rfl⟩)

private theorem isIrreducibleSocle_of_multiplicity
    (hD : D.IsIrreducible) (j : D ⟶ A) (hj : Function.Injective (hom j))
    (hA : HasJordanHolderMultiplicity A.obj D.obj 1)
    (hiso : ∀ E : SmoothRep.{0, uG, uV} ℂ G, E.IsIrreducible →
      ∀ i : E ⟶ A, Function.Injective (hom i) → Nonempty (E ≅ D)) :
    IsIrreducibleSocle A.representation D.representation := by
  let F : SmoothRep.{0, uG, uV} ℂ G ⥤ Rep.{uV} ℂ G := SmoothRep.toRep
  let : F.Additive := ⟨fun {_ _} {_ _} => rfl⟩
  obtain ⟨_, _, _, _, _, _, _, huniq⟩ :=
    multiplicityOneSocleCore F A D.obj hA ⟨D, hD, j, hj⟩
      (fun E hE i hi => ⟨1, simpleMultiplicityOne hE (hiso E hE i hi), Nat.zero_lt_one⟩)
  exact ⟨hD, hom j, hj, fun W _ _ ρ hρ f hf =>
    (huniq W ρ hρ f hf).trans (huniq D D.representation hD (hom j) hj).symm⟩

private theorem isIrreducibleHead_of_multiplicity
    (hE : E.IsIrreducible) (q : B ⟶ E) (hq : Function.Surjective (hom q))
    (hB : HasJordanHolderMultiplicity B.obj D.obj 1)
    (hiso : ∀ W : SmoothRep.{0, uG, uV} ℂ G, W.IsIrreducible →
      ∀ p : B ⟶ W, Function.Surjective (hom p) → Nonempty (W ≅ D)) :
    IsIrreducibleHead B.representation E.representation := by
  let F : SmoothRep.{0, uG, uV} ℂ G ⥤ Rep.{uV} ℂ G := SmoothRep.toRep
  let : F.Additive := ⟨fun {_ _} {_ _} => rfl⟩
  obtain ⟨_, _, _, _, _, _, _, huniq⟩ :=
    multiplicityOneHeadCore F B D.obj hB ⟨E, hE, q, hq⟩
      (fun W hW p hp => ⟨1, simpleMultiplicityOne hW (hiso W hW p hp), Nat.zero_lt_one⟩)
  exact ⟨hE, hom q, hq, fun W _ _ ρ hρ f hf =>
    (huniq W ρ hρ f hf).trans (huniq E E.representation hE (hom q) hq).symm⟩

private theorem subquotient_of_embedding (f : E ⟶ A) (hf : Function.Injective (hom f)) :
    IsSubquotient E A :=
  isSubquotient_iff_exists.mpr ⟨E, f, 𝟙 E, hf, Function.surjective_id⟩

private theorem subquotient_of_projection (f : B ⟶ E) (hf : Function.Surjective (hom f)) :
    IsSubquotient E B :=
  isSubquotient_iff_exists.mpr ⟨B, 𝟙 B, f, Function.injective_id, hf⟩

/-- Every simple subrepresentation is the strong socle if an exact functor detects all
simple subrepresentations by one occurrence of a simple test object. -/
theorem isIrreducibleSocle_of_exactImage
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J) (hA : A.HasFiniteLength)
    {T : SmoothRep.{0, uH, uV} ℂ H} (hT : T.IsIrreducible)
    (hJT : HasJordanHolderMultiplicity (J.obj A).obj T.obj 1)
    (hsub : ∀ W : SmoothRep.{0, uG, uV} ℂ G, W.IsIrreducible →
      ∀ j : W ⟶ A, Function.Injective (hom j) → IsSubquotient T (J.obj W))
    (hD : D.IsIrreducible) (j : D ⟶ A) (hj : Function.Injective (hom j)) :
    IsIrreducibleSocle A.representation D.representation ∧
      HasJordanHolderMultiplicity A.obj D.obj 1 := by
  obtain ⟨hm, hdet⟩ := multiplicity_one_of_exactImage J hJ hA hD
    (subquotient_of_embedding j hj) hT (hsub D hD j hj) hJT
  exact ⟨isIrreducibleSocle_of_multiplicity hD j hj hm
    (fun W hW i hi => (hdet W hW (subquotient_of_embedding i hi)
      (hsub W hW i hi)).map Iso.symm), hm⟩

private theorem multiplicity_of_matching_factors (h : HaveSameJordanHolderFactors A.obj B.obj)
    (hA : HasJordanHolderMultiplicity A.obj D.obj 1) :
    HasJordanHolderMultiplicity B.obj D.obj 1 := by
  obtain ⟨r, s, t, hs, ht, e, he⟩ := h
  have hcount : s.factorMultiplicity D.obj = t.factorMultiplicity D.obj := by
    apply Nat.card_congr
    refine e.subtypeEquiv fun i => ?_
    obtain ⟨iso⟩ := he i
    exact ⟨fun ⟨f⟩ => ⟨iso.symm.trans f⟩, fun ⟨f⟩ => ⟨iso.trans f⟩⟩
  have hcnt := HasJordanHolderMultiplicity.unique ⟨r, s, hs, rfl⟩ hA
  exact ⟨r, t, ht, hcount.symm.trans hcnt⟩

/-- When `A` and `B` have matching composition factors, a single simple test occurrence
in `J A` identifies both the strong socle of `A` and the strong head of `B`, provided every
simple subobject of `A` and every simple quotient of `B` is detected by that test object. -/
theorem commonEndpoints_of_exactImage
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (hAB : HaveSameJordanHolderFactors A.obj B.obj)
    {T : SmoothRep.{0, uH, uV} ℂ H} (hT : T.IsIrreducible)
    (hJT : HasJordanHolderMultiplicity (J.obj A).obj T.obj 1)
    (hsub : ∀ W : SmoothRep.{0, uG, uV} ℂ G, W.IsIrreducible →
      ∀ j : W ⟶ A, Function.Injective (hom j) → IsSubquotient T (J.obj W))
    (hquot : ∀ W : SmoothRep.{0, uG, uV} ℂ G, W.IsIrreducible →
      ∀ q : B ⟶ W, Function.Surjective (hom q) → IsSubquotient T (J.obj W))
    (hD : D.IsIrreducible) (j : D ⟶ A) (hj : Function.Injective (hom j))
    (hE : E.IsIrreducible) (q : B ⟶ E) (hq : Function.Surjective (hom q)) :
    IsIrreducibleSocle A.representation D.representation ∧
      HasJordanHolderMultiplicity A.obj D.obj 1 ∧
      IsIrreducibleHead B.representation D.representation := by
  obtain ⟨hm, hdet⟩ := multiplicity_one_of_exactImage J hJ hA hD
    (subquotient_of_embedding j hj) hT (hsub D hD j hj) hJT
  have hEquiv (W : SmoothRep.{0, uG, uV} ℂ G) (hW : W.IsIrreducible)
      (p : B ⟶ W) (hp : Function.Surjective (hom p)) : Nonempty (W ≅ D) :=
    (hdet W hW (HeadDetectingCount.isSubquotient_of_haveSameJordanHolderFactors
      hB hA (haveSameJordanHolderFactors_symm hAB) hW (subquotient_of_projection p hp))
      (hquot W hW p hp)).map Iso.symm
  obtain ⟨e⟩ := hEquiv E hE q hq
  exact ⟨isIrreducibleSocle_of_multiplicity hD j hj hm
    (fun W hW i hi => (hdet W hW (subquotient_of_embedding i hi)
      (hsub W hW i hi)).map Iso.symm),
    hm, (isIrreducibleHead_of_multiplicity hE q hq
      (multiplicity_of_matching_factors hAB hm) hEquiv).of_targetEquiv (equivOfIso e)⟩

end Langlands.Classification
