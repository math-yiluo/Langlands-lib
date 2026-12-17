import Langlands.GroupScheme.SectionOrbitFrames
import Langlands.GroupScheme.SectionOrbitStabilizerProof
import Langlands.GroupScheme.StabilizerTransportProof

/-! # Local frames over an orbit section -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R T : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z) (c : T ⟶ C)
  (P : FppfTorsor ((baseChange T.hom).obj G))
  (φ : (Over.map T.hom).obj P.X ⟶ R)

/-- Pull the orbit map back to the torsor, then translate the tautological
point by the inverse of the resulting group element. -/
theorem exists_sectionFrame (p : G.X ⊗ C ⟶ R) [Smooth p.left] [Surjective p.left]
    (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (hp : p ≫ i = sectionOrbit b ε) (h : IsOrbitObject b χ i c P φ) :
    ∃ V : Over T.left, Flat V.hom ∧ LocallyOfFinitePresentation V.hom ∧ Surjective V.hom ∧
      ∃ x : V ⟶ P.X, IsSectionFrame ε i c P φ x := by
  let V := Over.mk (pullback.fst φ.left p.left ≫ P.X.hom)
  let x : V ⟶ P.X := Over.homMk (pullback.fst φ.left p.left)
  let q : (Over.map T.hom).obj V ⟶ G.X ⊗ C :=
    Over.homMk (pullback.snd φ.left p.left) (by
      rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w φ]
      exact (Category.assoc _ _ _).symm)
  have hq : q ≫ p = (Over.map T.hom).map x ≫ φ := by
    apply Over.OverMorphism.ext
    exact pullback.condition.symm
  have hc : q ≫ snd G.X C = basePoint V ≫ c := by
    rw [← sectionOrbit_comp b χ ε hχ hε, ← hp, Category.assoc p, ← Category.assoc, hq, Category.assoc,
      h.1, ← Category.assoc, map_basePoint]
  let g := (baseChangePointsEquiv T.hom G V).symm (q ≫ fst G.X C)
  have hx : (Over.map T.hom).map x ≫ φ ≫ i =
      b.act (q ≫ fst G.X C) (basePoint V ≫ c ≫ ε) := by
    rw [← Category.assoc, ← hq, Category.assoc, hp, sectionOrbit, SchemeAction.naturality,
      ← Category.assoc q (snd G.X C), hc, Category.assoc]
  refine ⟨V, ?_, ?_, ?_, g⁻¹ • x, ?_⟩
  · dsimp only [V, Over.mk_hom]
    infer_instance
  · dsimp only [V, Over.mk_hom]
    infer_instance
  · dsimp only [V, Over.mk_hom]
    infer_instance
  · rw [IsSectionFrame, h.2, hx, map_inv]
    simp only [g, MulEquiv.apply_symm_apply, ← SchemeAction.act_mul, inv_mul_cancel,
      SchemeAction.act_one]

/-- Translating a frame preserves the frame equation exactly for the points
in the image of the pulled-back section stabilizer. -/
theorem sectionFrame_smul_iff (h : IsOrbitObject b χ i c P φ)
    {V : Over T.left} {x : V ⟶ P.X} (hx : IsSectionFrame ε i c P φ x)
    (g : V ⟶ ((baseChange T.hom).obj G).X) :
    IsSectionFrame ε i c P φ (g • x) ↔
      ∃ j : V ⟶ ((baseChange c.left).obj (fibreGroup b ε)).X,
        j ≫ (sectionGroupInclusion b ε c).hom.hom = g := by
  unfold IsSectionFrame at hx ⊢
  rw [h.2, hx, ← mem_range_fibreInclusion_iff b (c ≫ ε), SubgroupFunctor.mem_range]
  let e := Descent.pullbackComparison ε.left c.left (c ≫ ε).left rfl (stabilizerGroup b)
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v ≫ e.inv.hom.hom, ?_⟩
    change _ ≫ (e.hom ≫ fibreInclusion b (c ≫ ε)).hom.hom = _
    rw [Grp.comp_hom_hom, ← Category.assoc, Category.assoc v, ← Grp.comp_hom_hom,
      e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  · rintro ⟨j, rfl⟩
    refine ⟨j ≫ e.hom.hom.hom, ?_⟩
    rw [sectionGroupInclusion, Grp.comp_hom_hom, Category.assoc]

theorem sectionOrbitFrames : SectionOrbitFramesStatement.{u} := by
  intro S G Z C R _ b χ ε i p _ _ hχ hε hp T c P φ h
  refine ⟨exists_sectionFrame b χ ε i c P φ p hχ hε hp h, ?_, ?_⟩
  · intro V x hx j
    exact (sectionFrame_smul_iff b χ ε i c P φ h hx _).mpr ⟨j, rfl⟩
  · intro V x y hx hy
    obtain ⟨g, hg, hu⟩ := P.simplyTransitive x y
    obtain ⟨j, hj⟩ := (sectionFrame_smul_iff b χ ε i c P φ h hx g).mp (hg.symm ▸ hy)
    refine ⟨j, by simpa only [hj] using hg, ?_⟩
    intro k hk
    have he := (hu _ hk).trans hj.symm
    have := (isClosedSubgroup_fibreInclusion b (c ≫ ε)).mono_overHom
    simp only [sectionGroupInclusion, Grp.comp_hom_hom, ← Category.assoc, cancel_mono] at he
    exact he

end Langlands.GroupScheme.ActionStabilizer
