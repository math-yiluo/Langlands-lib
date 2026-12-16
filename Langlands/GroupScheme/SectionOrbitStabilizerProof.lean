import Langlands.GroupScheme.SectionOrbitStabilizer

/-! # The orbit square for a section of an invariant map -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S} (b : SchemeAction G Z)
  (χ : Z ⟶ C) (ε : C ⟶ Z)

/-- The value of the invariant along a family of orbits is the parameter. -/
theorem sectionOrbit_comp (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C) :
    sectionOrbit b ε ≫ χ = snd G.X C := by
  rw [sectionOrbit, SchemeAction.act, Category.assoc, hχ, lift_snd_assoc,
    Category.assoc, hε, Category.comp_id]

theorem sectionStabIncl_comp :
    sectionStabIncl b ε ≫ sectionOrbit b ε = pullback.snd (stabProj b) ε ≫ ε := by
  rw [sectionOrbit, SchemeAction.naturality, sectionStabIncl, lift_fst,
    lift_snd_assoc, ← pullback.condition, ← SchemeAction.naturality, act_stabGroup_stabProj]

/-- The pullback of the orbit along the section classifies a parameter and
an element fixing the corresponding point. -/
theorem isPullback_sectionStabIncl (hχ : b.hom ≫ χ = snd G.X Z ≫ χ)
    (hε : ε ≫ χ = 𝟙 C) :
    IsPullback (sectionStabIncl b ε) (pullback.snd (stabProj b) ε) (sectionOrbit b ε) ε := by
  have hparam (s : PullbackCone (sectionOrbit b ε) ε) :
      s.fst ≫ snd G.X C = s.snd := by
    rw [← sectionOrbit_comp b χ ε hχ hε, ← Category.assoc, s.condition, Category.assoc,
      hε, Category.comp_id]
  have hfix (s : PullbackCone (sectionOrbit b ε) ε) :
      b.act (s.fst ≫ fst G.X C) (s.snd ≫ ε) = s.snd ≫ ε := by
    calc
      _ = b.act (s.fst ≫ fst G.X C) (s.fst ≫ snd G.X C ≫ ε) := by
        rw [← Category.assoc, hparam]
      _ = s.fst ≫ sectionOrbit b ε := (SchemeAction.naturality b _ _ _).symm
      _ = _ := s.condition
  let L (s : PullbackCone (sectionOrbit b ε) ε) : s.pt ⟶ pullback (stabProj b) ε :=
    pullback.lift (stabLift b _ _ (hfix s)) s.snd (stabLift_stabProj b _ _ _)
  have h := sectionStabIncl_comp b ε
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ h) ?_
  refine PullbackCone.IsLimit.mk h L ?_ ?_ ?_
  · intro s
    dsimp only [L]
    apply CartesianMonoidalCategory.hom_ext
    · rw [sectionStabIncl, Category.assoc, lift_fst, pullback.lift_fst_assoc,
        stabLift_stabGroup]
    · rw [sectionStabIncl, Category.assoc, lift_snd, pullback.lift_snd, hparam]
  · intro s
    exact pullback.lift_snd _ _ _
  · intro s m hm hn
    dsimp only [L]
    apply pullback.hom_ext
    · apply stab_hom_ext b
      · have e := congrArg (fun f => f ≫ fst G.X C) hm
        rw [sectionStabIncl, Category.assoc, lift_fst] at e
        rw [Category.assoc, pullback.lift_fst, stabLift_stabGroup, e]
      · rw [Category.assoc, pullback.condition, ← Category.assoc, hn,
          pullback.lift_fst, stabLift_stabProj]
    · rw [pullback.lift_snd, hn]

/-- Smoothness of the orbit gives smoothness of the group over the section. -/
theorem smooth_sectionStabilizer (hχ : b.hom ≫ χ = snd G.X Z ≫ χ)
    (hε : ε ≫ χ = 𝟙 C) (ha : Smooth (sectionOrbit b ε).left) :
    Smooth ((GroupScheme.baseChange ε.left).obj (stabilizerGroup b)).X.hom := by
  have hp := (isPullback_sectionStabIncl b χ ε hχ hε).map (Over.forget S)
  have hs : Smooth (pullback.snd (stabProj b) ε).left :=
    MorphismProperty.of_isPullback (P := @Smooth) hp ha
  have h : IsPullback (pullback.fst (stabProj b) ε).left (pullback.snd (stabProj b) ε).left
      (stabProj b).left ε.left :=
    (IsPullback.of_hasPullback (stabProj b) ε).map (Over.forget S)
  change Smooth (pullback.snd (stabProj b).left ε.left)
  rw [← h.isoPullback_inv_snd]
  infer_instance

theorem sectionOrbitStabilizer : SectionOrbitStabilizerStatement.{u} := by
  intro S G Z C b χ ε hχ hε
  exact ⟨isPullback_sectionStabIncl b χ ε hχ hε, smooth_sectionStabilizer b χ ε hχ hε⟩

end Langlands.GroupScheme.ActionStabilizer
