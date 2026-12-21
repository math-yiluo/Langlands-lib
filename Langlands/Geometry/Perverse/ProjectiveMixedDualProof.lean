import Langlands.Geometry.Perverse.ProjectiveMixedDual
import Langlands.Geometry.Perverse.ProjectiveCoordinatesProof
import Langlands.Geometry.Perverse.MixedExceptionalFiberProof
import WeilConjectures.WeilSheaf.VerdierDualLocalization

/-! # Duality over a dense open by induction on projective coordinates -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ι : PadicAlgCl ℓ →+* ℂ)

section Open

variable {U X : Scheme.{u}} [U.Over (Spec (.of k))] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]
  [IsSeparated (U ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k))] (x : U)

set_option maxHeartbeats 700000 in
omit [QuasiCompact j] in
private lemma nearOpen (K : WeilComplex k ℓ X) :
    WeilMixedNear ι (j x) K ↔ WeilMixedNear ι x ((WeilComplex.upperStar j).obj K) := by
  constructor
  · rintro ⟨V, hx, hV⟩
    let W := j ⁻¹ᵁ V
    exact ⟨W, hx, (WeilMixed ι).prop_of_iso ((WeilComplex.upperStarCompIso W.ι j).app K)
      (mixed_of_range_subset (W.ι ≫ j) (by rintro _ ⟨z, rfl⟩; exact z.2) hV)⟩
  · rintro ⟨W, hx, hW⟩
    let g := (j.isoImage W).inv ≫ W.ι
    have hg : g ≫ j = (j ''ᵁ W).ι := by simp [g]
    have : g.IsOver (Spec (.of k)) := by
      rw [Scheme.Hom.isOver_iff, ← comp_over j, ← Category.assoc, hg, comp_over]
    have hr : Set.range g ⊆ W := by rintro _ ⟨z, rfl⟩; exact ((j.isoImage W).inv z).2
    have hm := mixed_of_range_subset (K := (WeilComplex.upperStar j).obj K) (ι := ι) g hr hW
    exact ⟨j ''ᵁ W, ⟨x, hx, rfl⟩, (WeilMixed ι).prop_of_iso
      (((WeilComplex.upperStarCompIso g j).symm ≪≫ WeilComplex.upperStarCongrIso hg).app K)
      hm⟩

private lemma nearDualExtension (L : WeilComplex k ℓ U) :
    WeilMixedNear ι (j x) (weilDual ((WeilComplex.derivedLowerShriek k ℓ j).obj L)) ↔
      WeilMixedNear ι x (weilDual L) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (U ↘ Spec (.of k))
  obtain ⟨e⟩ := WeilComplex.nonempty_verdierDual_derivedLowerShriek_iso j L
  exact (nearOpen ι j x _).trans ((WeilMixedNear ι x).prop_iff_of_iso
    ((WeilComplex.upperStar j).mapIso e ≪≫ WeilComplex.upperStarDerivedLowerStarIso j (weilDual L)))

private lemma nearDualOpen (K : WeilComplex k ℓ X) :
    WeilMixedNear ι (j x) (weilDual K) ↔
      WeilMixedNear ι x (weilDual ((WeilComplex.upperStar j).obj K)) := by
  obtain ⟨e⟩ := (mixedFiniteComplement k ℓ ι _ _ j K).1
  exact (nearOpen ι j x _).trans ((WeilMixedNear ι x).prop_iff_of_iso e)

end Open

private lemma smallerChart (N : Type u) [Finite N] (i : N) :
    Nat.card {j : N // j ≠ i} < Nat.card N := by
  classical
  let := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)

private def ProjectiveBound (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (N : Type u) [Finite N] : Prop :=
  ∀ (S : Scheme.{u}) [S.Over (Spec (.of k))] [AlgebraicGeometry.IsIntegral S]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    [IsSeparated (S ↘ Spec (.of k))],
    letI : LocallyOfFiniteType (ℙ(N; S) ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (ℙ(N; S) ↘ S ≫ S ↘ Spec (.of k)))
    letI : QuasiCompact (ℙ(N; S) ↘ Spec (.of k)) :=
      inferInstanceAs (QuasiCompact (ℙ(N; S) ↘ S ≫ S ↘ Spec (.of k)))
    letI : IsSeparated (ℙ(N; S) ↘ Spec (.of k)) :=
      inferInstanceAs (IsSeparated (ℙ(N; S) ↘ S ≫ S ↘ Spec (.of k)))
    ∀ K : WeilComplex k ℓ ℙ(N; S), WeilMixed ι K →
      ∃ V : S.Opens, genericPoint S ∈ V ∧ ∀ x : ℙ(N; S),
        (ℙ(N; S) ↘ S) x ∈ V → WeilMixedNear ι x (weilDual K)

set_option maxHeartbeats 2200000 in
private lemma projectiveStep (N : Type u) [Finite N]
    (ih : ∀ i : N, ProjectiveBound k ι {j : N // j ≠ i}) : ProjectiveBound k ι N := by
  intro S _ _ _ _ _ K hK
  let p := ℙ(N; S) ↘ S
  have : p.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (ℙ(N; S) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (p ≫ S ↘ Spec (.of k)))
  have : QuasiCompact (ℙ(N; S) ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (p ≫ S ↘ Spec (.of k)))
  have : IsSeparated (ℙ(N; S) ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (p ≫ S ↘ Spec (.of k)))
  let E := mixedExceptional ι (weilDual K)
  have hcl : IsClosed E := (mixedExceptionalFiber k ℓ ι _ (weilDual K)).1
  refine ⟨⟨(p '' E)ᶜ, (p.isClosedMap _ hcl).isOpen_compl⟩, ?_, ?_⟩
  · apply (mixedExceptionalFiber k ℓ ι _ K).2.2 S p |>.2 hK
    apply (projectiveCoordinates S N).2
    intro i r
    let M := {j : N // j ≠ i}
    let L := 𝔸(PUnit.{u+1}; S)
    let A := 𝔸(M; S)
    let a : A ⟶ ℙ(N; S) := (ProjectiveSpace.standardOpenIso N S i).inv ≫
      (ProjectiveSpace.standardOpen N S i).ι
    have ha : a ≫ p = A ↘ S := by
      rw [Category.assoc, ProjectiveSpace.standardOpenIso_inv_ι_over]
    have : a.IsOver (Spec (.of k)) := by
      rw [Scheme.Hom.isOver_iff, ← comp_over p, ← Category.assoc, ha]; rfl
    have : LocallyOfFiniteType (A ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (A ↘ S ≫ S ↘ Spec (.of k)))
    have : QuasiCompact (A ↘ Spec (.of k)) :=
      inferInstanceAs (QuasiCompact (A ↘ S ≫ S ↘ Spec (.of k)))
    have : IsSeparated (A ↘ Spec (.of k)) :=
      inferInstanceAs (IsSeparated (A ↘ S ≫ S ↘ Spec (.of k)))
    have : LocallyOfFiniteType (L ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (L ↘ S ≫ S ↘ Spec (.of k)))
    have : QuasiCompact (L ↘ Spec (.of k)) :=
      inferInstanceAs (QuasiCompact (L ↘ S ≫ S ↘ Spec (.of k)))
    have : IsSeparated (L ↘ Spec (.of k)) :=
      inferInstanceAs (IsSeparated (L ↘ S ≫ S ↘ Spec (.of k)))
    let q := ℙ(M; L) ↘ L
    have : LocallyOfFiniteType (ℙ(M; L) ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (q ≫ L ↘ Spec (.of k)))
    have : QuasiCompact (ℙ(M; L) ↘ Spec (.of k)) :=
      inferInstanceAs (QuasiCompact (q ≫ L ↘ Spec (.of k)))
    have : IsSeparated (ℙ(M; L) ↘ Spec (.of k)) :=
      inferInstanceAs (IsSeparated (q ≫ L ↘ Spec (.of k)))
    obtain ⟨j, hj, hjq⟩ := (projectiveCoordinates S M).1 r
    have : j.IsOver (Spec (.of k)) := by
      rw [Scheme.Hom.isOver_iff]
      change j ≫ q ≫ (L ↘ S) ≫ S ↘ Spec (.of k) = _
      rw [← Category.assoc, hjq, ← Category.assoc, AffineSpace.reindex_over]
      rfl
    have := isNoetherian_of_locallyOfFiniteType (ℙ(N; S) ↘ Spec (.of k))
    have := isNoetherian_of_locallyOfFiniteType (ℙ(M; L) ↘ Spec (.of k))
    let B := (WeilComplex.upperStar a).obj K
    have hB : WeilMixed ι B := by
      obtain ⟨w, hw⟩ := hK
      exact ⟨w, (finiteWeightDetection k ℓ ι _ _ a).1 K w hw⟩
    have hjB := (weilMixed k ℓ ι A).2.2.2 _ j B hB
    obtain ⟨V, hV, hm⟩ := ih i L _ hjB
    refine ⟨V, ⟨_, hV⟩, ?_⟩
    intro x hx hxV
    have hx' : q (j x) ∈ V := by rw [← Scheme.Hom.comp_apply, hjq]; exact hxV
    exact hx ((nearDualOpen ι a x K).mpr ((nearDualExtension ι j x B).mp (hm _ hx')))
  · intro x hx
    by_contra h
    exact hx ⟨x, h, rfl⟩

/-- Local comparison on opens and generic mixedness of duals on projective space. -/
theorem projectiveMixedDual : ProjectiveMixedDualStatement.{u} := by
  intro k _ _ ℓ _ _ ι
  refine ⟨?_, ?_⟩
  · intro U X _ _ _ _ _ _ _ _ j _ _ _ x
    exact ⟨nearOpen ι j x, nearDualExtension ι j x⟩
  have aux : ∀ n : ℕ, ∀ (N : Type u) [Finite N], Nat.card N = n → ProjectiveBound k ι N := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro N _ hn
      apply projectiveStep
      intro i
      exact ih _ ((smallerChart N i).trans_eq hn) _ rfl
  intro S _ _ _ _ _ N _
  exact aux _ N rfl S

end Langlands.Geometry.Perverse
