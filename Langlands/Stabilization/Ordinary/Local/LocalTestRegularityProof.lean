import Langlands.Stabilization.Ordinary.Local.LocalTestRegularity
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.GroupScheme.Rational.PointTopology

/-! # From local plots to a Lie group of rational points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme Langlands.Geometry.Manifold
open scoped CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology
set_option backward.isDefEq.respectTransparency false

local instance affineTopology {k : Type} [RCLike k]
    (G : Langlands.GroupScheme (Spec (CommRingCat.of k))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of k k)) :=
  G.affinePointsTopologicalSpace (CommAlgCat.of k k)

private theorem pullLie {E G M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
    [ChartedSpace E M] [LieGroup 𝓘(ℝ, E) ∞ M]
    (e : G ≃ₜ M) (em : G ≃* M) (he : ∀ x, e x = em x) :
    let := pullbackChartedSpace (H := E) e
    LieGroup 𝓘(ℝ, E) ∞ G := by
  let := pullbackChartedSpace (H := E) e
  let := pullbackIsManifold 𝓘(ℝ, E) ∞ e
  have h := contMDiff_pullback_toFun 𝓘(ℝ, E) ∞ e
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · apply (contMDiff_pullback_iff 𝓘(ℝ, E) ∞ _ e _).mpr
    convert (h.comp contMDiff_fst).mul (h.comp contMDiff_snd) using 1
    funext p
    exact (he _).trans ((map_mul em p.1 p.2).trans (congrArg₂ (· * ·) (he _).symm (he _).symm))
  · apply (contMDiff_pullback_iff 𝓘(ℝ, E) ∞ _ e _).mpr
    convert h.inv using 1
    funext x
    exact (he _).trans ((map_inv em x).trans (congrArg Inv.inv (he _).symm))

private theorem comparePlots {k : Type} [RCLike k]
    (G : Langlands.GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
    {d : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom) (c : k →+* ℂ)
    (hc : Isometry c) (f : G.affinePoints (CommAlgCat.of k k) → ℂ) :
    let := General.affineBaseChangeChartedSpace k k G hG
    G.IsPlotSmooth (CommAlgCat.of k k) c f ↔ ContMDiff 𝓘(ℝ, Fin d → k) 𝓘(ℝ, ℂ) ∞ f := by
  let := General.affineBaseChangeChartedSpace k k G hG
  let L : k →L[ℝ] ℂ := c.toAddMonoidHom.toRealLinearMap hc.continuous
  obtain ⟨r, hr⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hc.injective)
  constructor
  · intro h
    apply h (Fin d → k) _ id
    have hp := (General.affineBaseChange_contMDiff_iff_coordinateSmooth k k G
      𝓘(ℝ, Fin d → k) hG id).mp contMDiff_id
    exact fun a => L.contDiff.contMDiff.comp (hp a)
  · intro h E _ _ M _ _ p hp
    apply h.comp
    apply (General.affineBaseChange_contMDiff_iff_coordinateSmooth k k G _ hG p).mpr
    intro a
    convert (LinearMap.toContinuousLinearMap r).contDiff.contMDiff.comp (hp a) using 1
    funext x
    exact (LinearMap.congr_fun hr (G.affinePointEvaluation (CommAlgCat.of k k) (p x) a)).symm

private theorem localAtlas {k : Type} [RCLike k] (C : Component k)
    (c : k →+* ℂ) (hc : Isometry c) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : ChartedSpace E C.points), LieGroup 𝓘(ℝ, E) ∞ C.points ∧
      ∀ f : C.points → ℂ, C.G.IsPlotSmooth (CommAlgCat.of k k) c
        (f ∘ (GaloisPointComparison.rationalCoeffEquiv k C.G).symm) ↔
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f := by
  let L : k →L[ℝ] ℂ := c.toAddMonoidHom.toRealLinearMap hc.continuous
  let : FiniteDimensional ℝ k := FiniteDimensional.of_injective L.toLinearMap hc.injective
  let := C.reductive.affineScheme
  let E := Fin C.reductive.smoothDimension → k
  let := General.affineBaseChangeChartedSpace k k C.G C.reductive.smoothDimension_spec
  let := General.affineBaseChangeLieGroup k k C.G C.reductive.smoothDimension_spec
  let e := GaloisPointComparison.rationalCoeffEquiv k C.G
  let b := rationalPointsAffineHomeomorph C.G
  have he : ∀ x, b x = e x := fun x => (GaloisPointComparison.rationalCoeffEquiv_eq k C.G x).symm
  let t : C.points ≃ₜ C.G.affinePoints (CommAlgCat.of k k) :=
    { e.toEquiv with continuous_toFun := b.continuous.congr he
                     continuous_invFun := b.symm.continuous.congr (fun y => e.injective
                       ((he _).symm.trans ((b.apply_symm_apply y).trans (e.apply_symm_apply y).symm))) }
  refine ⟨E, inferInstance, inferInstance, inferInstance, pullbackChartedSpace t,
    pullLie (E := E) t e (fun _ => rfl), ?_⟩
  intro f
  exact (comparePlots C.G C.reductive.smoothDimension_spec c hc (f ∘ t.symm)).trans
    (contMDiff_from_pullback_iff 𝓘(ℝ, E) ∞ 𝓘(ℝ, ℂ) t f).symm

private theorem atInfinity {F : Type} [Field F] [NumberField F]
    (w : NumberField.InfinitePlace F) (C : Component (AtPlace F (.inl w))) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : ChartedSpace E C.points), LieGroup 𝓘(ℝ, E) ∞ C.points ∧
      ∀ (K : Subgroup C.points) (f : C.points → ℂ),
        f ∈ LocalTestData.smooth (.inl w) C K ↔
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f ∧ f ∈ LocalTestData.biFinite K := by
  let : RCLike w.Completion := InfinitePlaceGroupPoints.completionRCLike F w
  obtain ⟨E, ng, ns, fd, atlas, hl, hp⟩ := localAtlas (k := w.Completion) C
    (NumberField.InfinitePlace.Completion.extensionEmbedding w)
    (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w)
  exact ⟨E, ng, ns, fd, atlas, hl, fun _ f => and_congr_left' (hp f)⟩

theorem localTestRegularity : LocalTestRegularityStatement := by
  intro F _ _
  refine ⟨?_, atInfinity⟩
  rintro (w | p) H i f
  · obtain ⟨E, _, _, _, _, _, h⟩ := atInfinity w (H.C i)
    exact ((h (H.K i) (f i).val).mp (f i).property.1).1.continuous
  · have h : IsLocallyConstant (f i).val := (f i).property.1
    exact h.continuous

end Langlands.Stabilization.Ordinary.Local
