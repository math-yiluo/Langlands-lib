import Langlands.AbelianScheme.ProjectiveLineTranslation
import Langlands.AbelianScheme.ProjectiveLineAbelianConstantStatement
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Rigidity

/-! # Morphisms from the projective line to an abelian variety are constant -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.ProjectiveSpace AlgebraicGeometry.ProjectiveLine
open CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open ProjectiveLineTranslation

variable {K : Type u} [Field K]

/-- The projective line over a field is geometrically reduced: its base change to a field `L` is
the projective line over `L`, which is integral. -/
instance geometricallyReduced_projectiveLine :
    GeometricallyReduced (ProjectiveLine (Spec (.of K)) ↘ Spec (.of K)) := by
  rw [geometricallyReduced_iff]
  introv L h
  exact ObjectProperty.prop_of_iso _
    (h.isoIsPullback _ _ (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) _)).symm
    (inferInstanceAs (IsReduced (ProjectiveLine (Spec (.of L)))))

namespace ProjectiveLineTranslation

/-- The translation of `ℙ¹` over `𝔸¹_K` by the coordinate is the identity on the fibre over
`0`: the composite `ℙ¹_K ⟶ ℙ¹_{𝔸¹_K} ⟶ ℙ¹_{𝔸¹_K} ⟶ ℙ¹_K` of the inclusion of the fibre over
`0`, the translation and the projection is the identity. -/
lemma map_zeroSection_translate_map :
    ProjectiveSpace.map (ULift.{u} (Fin 2))
        (AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of K))) ≫
      translate (AffineSpace.coord (Spec (.of K)) PUnit.unit) ≫
      ProjectiveSpace.map (ULift.{u} (Fin 2)) (𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K)) =
    𝟙 _ := by
  refine projectiveLine_hom_ext _ ?_ ?_
  · rw [Category.comp_id, affineChart_eq_homOfSections, homOfSections_map_assoc,
      homOfSections_pairSections_one_translate_assoc, homOfSections_map]
    refine homOfSections_congr (by rw [Category.assoc, AffineSpace.zeroSection_over,
      Category.comp_id]) ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.zeroSection_appTop_coord,
      map_zero, add_zero]
  · rw [Category.comp_id, infinityChart_eq_homOfSections, homOfSections_map_assoc,
      homOfSections_one_pairSections_translate_assoc, homOfSections_map]
    refine homOfSections_congr (by rw [Category.assoc, AffineSpace.zeroSection_over,
      Category.comp_id]) ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.zeroSection_appTop_coord,
      map_zero, zero_mul, add_zero]

/-- **Translation invariance.** Let `B` be an abelian scheme over a field `K` and
`f : ℙ¹_K ⟶ B` a morphism over `K`. Then `f` is invariant under the translations of `ℙ¹`: with
`π : ℙ¹_{𝔸¹_K} ⟶ ℙ¹_K` the projection and `τ` the translation by the coordinate `s` of `𝔸¹_K`,
`f (x + s) = f x`, that is, `τ ≫ π ≫ f = π ≫ f`. By the rigidity lemma applied to the morphism
`(x, s) ↦ f (x + s) - f x` on `ℙ¹_K ×_K 𝔸¹_K`, which vanishes on the fibre `s = 0`, this
morphism depends only on `s`; it vanishes at `x = ∞`, which every translation fixes. -/
lemma translate_map_comp_eq (B : AbelianScheme (Spec (.of K)))
    (f : ProjectiveLine (Spec (.of K)) ⟶ B.X.left)
    (hf : f ≫ B.X.hom = ProjectiveLine (Spec (.of K)) ↘ Spec (.of K)) :
    translate (AffineSpace.coord (Spec (.of K)) PUnit.unit) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2))
          (𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K)) ≫ f =
      ProjectiveSpace.map (ULift.{u} (Fin 2))
        (𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K)) ≫ f := by
  let S := 𝔸(PUnit.{u + 1}; Spec (.of K))
  let π : ProjectiveLine S ⟶ ProjectiveLine (Spec (.of K)) :=
    ProjectiveSpace.map (ULift.{u} (Fin 2)) (S ↘ Spec (.of K))
  let τ : ProjectiveLine S ⟶ ProjectiveLine S :=
    translate (AffineSpace.coord (Spec (.of K)) PUnit.unit)
  have hπ : π ≫ ProjectiveLine (Spec (.of K)) ↘ Spec (.of K) =
      ProjectiveLine S ↘ S ≫ S ↘ Spec (.of K) :=
    ProjectiveSpace.map_over _ _
  let W : Over (Spec (.of K)) := Over.mk (ProjectiveLine S ↘ S ≫ S ↘ Spec (.of K))
  let P : Over (Spec (.of K)) := Over.mk (ProjectiveLine (Spec (.of K)) ↘ Spec (.of K))
  let So : Over (Spec (.of K)) := Over.mk (S ↘ Spec (.of K))
  let fo : P ⟶ B.X := Over.homMk f hf
  let τo : W ⟶ P := Over.homMk (τ ≫ π) (by
    change (τ ≫ π) ≫ ProjectiveLine (Spec (.of K)) ↘ Spec (.of K) =
      ProjectiveLine S ↘ S ≫ S ↘ Spec (.of K)
    rw [Category.assoc, hπ, translate_over_assoc])
  let πo : W ⟶ P := Over.homMk π hπ
  let G : W ⟶ B.X := (τo ≫ fo) / (πo ≫ fo)
  have hG {V : Over (Spec (.of K))} (a : V ⟶ W) (ha : a ≫ τo = a ≫ πo) : a ≫ G = 1 := by
    rw [GrpObj.comp_div, ← Category.assoc, ha, Category.assoc, div_self']
  let φ := AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of K))
  have hφ : φ ≫ S ↘ Spec (.of K) = 𝟙 _ := AffineSpace.zeroSection_over _ _
  let φo : P ⟶ W := Over.homMk (ProjectiveSpace.map (ULift.{u} (Fin 2)) φ) (by
    change _ ≫ ProjectiveLine S ↘ S ≫ S ↘ Spec (.of K) =
      ProjectiveLine (Spec (.of K)) ↘ Spec (.of K)
    rw [ProjectiveSpace.map_over_assoc, hφ, Category.comp_id])
  have hφG : φo ≫ G = 1 := hG φo (by
    ext1
    change ProjectiveSpace.map _ φ ≫ τ ≫ π = ProjectiveSpace.map _ φ ≫ π
    rw [map_zeroSection_translate_map, ← ProjectiveSpace.map_comp, hφ, ProjectiveSpace.map_id])
  let ιo : So ⟶ W := Over.homMk (infinity S) (by
    change infinity S ≫ ProjectiveLine S ↘ S ≫ S ↘ Spec (.of K) = S ↘ Spec (.of K)
    rw [infinity_over_assoc])
  have hιG : ιo ≫ G = 1 := hG ιo (by
    ext1
    change infinity S ≫ τ ≫ π = infinity S ≫ π
    rw [infinity_translate_assoc])
  -- the unit morphism `V ⟶ B` is constant, as it factors through `Spec K`
  have hone {V : Over (Spec (.of K))} (a b : V.left) :
      (1 : V ⟶ B.X).left a = (1 : V ⟶ B.X).left b := by
    rw [← MonObj.comp_one (Over.homMk V.hom (Category.comp_id _) :
      V ⟶ Over.mk (𝟙 (Spec (.of K))))]
    change ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left (V.hom a)) =
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B.X).left (V.hom b)
    rw [Subsingleton.elim (V.hom a) (V.hom b)]
  have hP := ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (S ↘ Spec (.of K))
  have hφP := ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) φ
  obtain ⟨h, hh⟩ := exists_eq_snd_comp (ProjectiveLine (Spec (.of K)) ↘ Spec (.of K))
    (S ↘ Spec (.of K)) B.X.hom (hP.isoPullback.inv ≫ G.left) (by
      rw [Category.assoc, Over.w G]
      change hP.isoPullback.inv ≫ ProjectiveLine S ↘ S ≫ S ↘ Spec (.of K) = _
      rw [hP.isoPullback_inv_snd_assoc, ← pullback.condition])
    (φ (IsLocalRing.closedPoint K)) (by
      have hfib (x : ↑(Limits.pullback (C := Scheme.{u})
            (ProjectiveLine (Spec (.of K)) ↘ Spec (.of K)) (S ↘ Spec (.of K))))
          (hx : (pullback.snd (ProjectiveLine (Spec (.of K)) ↘ Spec (.of K))
            (S ↘ Spec (.of K))) x = φ (IsLocalRing.closedPoint K)) :
          ∃ p, (hP.isoPullback.inv ≫ G.left) x = (1 : P ⟶ B.X).left p := by
        have hx' : (ProjectiveLine S ↘ S) (hP.isoPullback.inv x) =
            φ (IsLocalRing.closedPoint K) := by
          rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, hx]
        obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback
          (f := ProjectiveLine S ↘ S) (g := φ) _ _ hx'
        refine ⟨hφP.isoPullback.inv z, ?_⟩
        rw [← hφG, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        change G.left _ = G.left (ProjectiveSpace.map _ φ (hφP.isoPullback.inv z))
        rw [← Scheme.Hom.comp_apply _ (ProjectiveSpace.map _ φ), hφP.isoPullback_inv_fst, hz]
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Hom.range_fiberι]
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      obtain ⟨p₁, hp₁⟩ := hfib x₁ hx₁
      obtain ⟨p₂, hp₂⟩ := hfib x₂ hx₂
      change (hP.isoPullback.inv ≫ G.left) x₁ = (hP.isoPullback.inv ≫ G.left) x₂
      rw [hp₁, hp₂, hone])
  have hGh : G.left = ProjectiveLine S ↘ S ≫ h := by
    rw [← hP.isoPullback_hom_snd, Category.assoc, ← hh, Iso.hom_inv_id_assoc]
  have hh1 : h = (1 : So ⟶ B.X).left := by
    have h₁ := congrArg CommaMorphism.left hιG
    change infinity S ≫ G.left = (1 : So ⟶ B.X).left at h₁
    rw [hGh] at h₁
    rwa [infinity_over_assoc] at h₁
  let pso : W ⟶ So := Over.homMk (ProjectiveLine S ↘ S) rfl
  have hG1 : G = 1 := by
    rw [← MonObj.comp_one pso]
    ext1
    rw [hGh, hh1]
    rfl
  have h₃ : τo ≫ fo = πo ≫ fo := div_eq_one.mp hG1
  have h₂ := congrArg Over.Hom.left h₃
  change (τ ≫ π) ≫ f = π ≫ f at h₂
  rwa [Category.assoc] at h₂

end ProjectiveLineTranslation

/-- **Morphisms from the projective line to an abelian variety are constant.** On the affine
chart, `f (t) = f (0 + t) = f (0)` by translation invariance; the affine chart is dense in the
reduced scheme `ℙ¹_K` and `B` is separated, so `f` is the constant map with value `f (0)`. -/
theorem projectiveLineAbelianConstant : ProjectiveLineAbelianConstantStatement.{u} := by
  intro K _ B f hf
  have key := translate_map_comp_eq B f hf
  let S := 𝔸(PUnit.{u + 1}; Spec (.of K))
  let π : ProjectiveLine S ⟶ ProjectiveLine (Spec (.of K)) :=
    ProjectiveSpace.map (ULift.{u} (Fin 2)) (S ↘ Spec (.of K))
  let σ : S ⟶ ProjectiveLine S :=
    homOfSections (𝟙 S) (pairSections 0 1) (span_range_pairSections_one 0)
  let z₀ : Spec (.of K) ⟶ ProjectiveLine (Spec (.of K)) :=
    homOfSections (𝟙 _) (pairSections 0 1) (span_range_pairSections_one 0)
  have h₁ : σ ≫ translate (AffineSpace.coord (Spec (.of K)) PUnit.unit) ≫ π =
      affineChart (Spec (.of K)) := by
    rw [homOfSections_pairSections_one_translate_assoc, homOfSections_map,
      affineChart_eq_homOfSections]
    exact homOfSections_congr (Category.id_comp _) (by simp)
  have h₂ : σ ≫ π = S ↘ Spec (.of K) ≫ z₀ := by
    rw [homOfSections_map, comp_homOfSections]
    exact homOfSections_congr (by rw [Category.id_comp, Category.comp_id])
      (by rw [appTop_pairSections, map_zero, map_one])
  have hU : affineChart (Spec (.of K)) ≫ f =
      affineChart (Spec (.of K)) ≫ ProjectiveLine (Spec (.of K)) ↘ Spec (.of K) ≫ z₀ ≫ f := by
    rw [← Category.assoc (affineChart _), affineChart_over, ← h₁]
    simp only [Category.assoc]
    rw [key, reassoc_of% h₂]
  have : IsDominant (affineChart (Spec (.of K))) := ⟨IsOpen.dense
    (IsOpenImmersion.isOpen_range _)
    ⟨_, AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of K)) (IsLocalRing.closedPoint K), rfl⟩⟩
  refine ⟨z₀ ≫ f, ext_of_isDominant_of_isSeparated B.X.hom ?_ (affineChart _) hU⟩
  rw [hf, Category.assoc, Category.assoc, hf]
  change _ = _ ≫ homOfSections _ _ _ ≫ _
  rw [homOfSections_over, Category.comp_id]

end Langlands.AbelianScheme
