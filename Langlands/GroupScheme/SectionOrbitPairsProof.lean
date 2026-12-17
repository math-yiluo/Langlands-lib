import Langlands.GroupScheme.SectionOrbitPairs
import Langlands.GroupScheme.SectionOrbitStabilizerProof
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Descent from a section to the transporter of a pair -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C W : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
  (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)

private theorem comp_action {T : Over S} (f : T ⟶ G.X ⊗ Z) :
    f ≫ b.hom = b.act (f ≫ fst G.X Z) (f ≫ snd G.X Z) := by
  rw [SchemeAction.act, ← comp_lift]
  simp

private theorem comp_sectionOrbit {T : Over S} (f : T ⟶ G.X ⊗ C) :
    f ≫ sectionOrbit b ε = b.act (f ≫ fst G.X C) (f ≫ snd G.X C ≫ ε) :=
  SchemeAction.naturality b _ _ _

include hε in
/-- Once a section translate of the second point is given, a transporter
to the first is equivalent to a section translate of the first. -/
theorem isPullback_actionPair_of_translate
    (w : W ⟶ pullback χ χ) (l : W ⟶ G.X ⊗ C)
    (hl : l ≫ sectionOrbit b ε = w ≫ pullback.snd χ χ) :
    ∃ t : pullback (w ≫ pullback.fst χ χ) (sectionOrbit b ε) ⟶ G.X ⊗ Z,
      IsPullback t (pullback.fst _ _) (actionPair b χ hχ) w := by
  let x := w ≫ pullback.fst χ χ
  let a := pullback.fst x (sectionOrbit b ε)
  let d := pullback.snd x (sectionOrbit b ε)
  have had : a ≫ w ≫ pullback.fst χ χ = d ≫ sectionOrbit b ε :=
    pullback.condition
  have he : l ≫ snd G.X C = w ≫ pullback.fst χ χ ≫ χ := by
    rw [← sectionOrbit_comp b χ ε hχ hε, ← Category.assoc, hl,
      Category.assoc, pullback.condition]
  have hc : d ≫ snd G.X C = a ≫ l ≫ snd G.X C := by
    rw [he, ← sectionOrbit_comp b χ ε hχ hε, ← Category.assoc, ← had]
    simp only [Category.assoc]
  let t := lift ((d ≫ fst G.X C) * (a ≫ l ≫ fst G.X C)⁻¹) (a ≫ l ≫ sectionOrbit b ε)
  have ht : t ≫ actionPair b χ hχ = a ≫ w := by
    apply pullback.hom_ext
    · rw [actionPair, Category.assoc, pullback.lift_fst, Category.assoc, had]
      dsimp only [t]
      rw [comp_action, lift_fst, lift_snd, comp_sectionOrbit b ε l,
        SchemeAction.naturality, comp_sectionOrbit b ε d, ← SchemeAction.act_mul,
        inv_mul_cancel_right, ← Category.assoc d, hc]
      simp only [Category.assoc]
    · dsimp only [t]
      rw [actionPair, Category.assoc, pullback.lift_snd, lift_snd, hl, Category.assoc]
  let k (s : PullbackCone (actionPair b χ hχ) w) :=
    lift ((s.fst ≫ fst G.X Z) * (s.snd ≫ l ≫ fst G.X C)) (s.snd ≫ l ≫ snd G.X C)
  have hfst (s : PullbackCone (actionPair b χ hχ) w) :
      s.fst ≫ b.hom = s.snd ≫ x := by
    have h := congrArg (fun f => f ≫ pullback.fst χ χ) s.condition
    rw [Category.assoc, show actionPair b χ hχ ≫ pullback.fst χ χ = b.hom from
      pullback.lift_fst _ _ _, Category.assoc] at h
    exact h
  have hsnd (s : PullbackCone (actionPair b χ hχ) w) :
      s.fst ≫ snd G.X Z = s.snd ≫ l ≫ sectionOrbit b ε := by
    have h := congrArg (fun f => f ≫ pullback.snd χ χ) s.condition
    rw [Category.assoc, show actionPair b χ hχ ≫ pullback.snd χ χ = snd G.X Z from
      pullback.lift_snd _ _ _, Category.assoc] at h
    rw [hl, h]
  have hk (s : PullbackCone (actionPair b χ hχ) w) :
      s.snd ≫ x = k s ≫ sectionOrbit b ε := by
    dsimp only [k]
    rw [← hfst s, comp_action, hsnd s, sectionOrbit, SchemeAction.naturality,
      SchemeAction.naturality, SchemeAction.naturality, lift_fst, lift_snd_assoc,
      SchemeAction.act_mul]
    simp only [Category.assoc]
  let L (s : PullbackCone (actionPair b χ hχ) w) := pullback.lift s.snd (k s) (hk s)
  have hla (s : PullbackCone (actionPair b χ hχ) w) : L s ≫ a = s.snd :=
    pullback.lift_fst _ _ _
  have hld (s : PullbackCone (actionPair b χ hχ) w) : L s ≫ d = k s :=
    pullback.lift_snd _ _ _
  refine ⟨t, IsPullback.of_isLimit (c := PullbackCone.mk _ _ ht) ?_⟩
  refine PullbackCone.IsLimit.mk ht L ?_ hla ?_
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [t]
      rw [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
        hld, ← Category.assoc (L s), hla]
      dsimp only [k]
      rw [lift_fst, mul_inv_cancel_right]
    · dsimp only [t]
      rw [Category.assoc, lift_snd, ← Category.assoc, hla, hsnd s]
  · intro s m hm hn
    apply pullback.hom_ext
    · exact hn.trans (hla s).symm
    · change m ≫ d = L s ≫ d
      rw [hld]
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [k]
        rw [lift_fst, ← hm, ← hn, Category.assoc, Category.assoc]
        dsimp only [t]
        rw [lift_fst, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc m a, inv_mul_cancel_right]
      · dsimp only [k]
        rw [lift_snd, Category.assoc, hc, ← Category.assoc m, hn]

theorem sectionOrbitPairs : SectionOrbitPairsStatement.{u} := by
  intro S G Z C b χ ε hχ hε hsm hsur hqc
  let p := sectionOrbit b ε
  let w := pullback.fst (pullback.snd χ χ) p
  let l := pullback.snd (pullback.snd χ χ) p
  have h1 : IsPullback l.left w.left p.left (pullback.snd χ χ).left :=
    (IsPullback.of_hasPullback (pullback.snd χ χ) p).flip.map (Over.forget S)
  have hw : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) w.left :=
    ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h1 hsur,
      MorphismProperty.of_isPullback (P := @Flat) h1 (inferInstanceAs (Flat (sectionOrbit b ε).left))⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) h1 hqc⟩
  obtain ⟨t, ht⟩ := isPullback_actionPair_of_translate b χ ε hχ hε w l
    pullback.condition.symm
  let x := w ≫ pullback.fst χ χ
  have h2 : IsPullback (pullback.snd x p).left (pullback.fst x p).left p.left x.left :=
    (IsPullback.of_hasPullback x p).flip.map (Over.forget S)
  have ht' : IsPullback t.left (pullback.fst x p).left (actionPair b χ hχ).left w.left :=
    ht.map (Over.forget S)
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ht'.flip hw
      (MorphismProperty.of_isPullback (P := @Smooth) h2 hsm),
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ht'.flip hw
      (MorphismProperty.of_isPullback (P := @Surjective) h2 hsur)⟩

end Langlands.GroupScheme.ActionStabilizer
