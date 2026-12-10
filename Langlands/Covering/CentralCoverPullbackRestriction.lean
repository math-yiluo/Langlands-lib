import Langlands.Automorphic.GroupSchemePointDifferential
import Langlands.Covering.CentralCoverPullback
import Langlands.Covering.CentralCoverRationalQuotient
import Langlands.Covering.CentralCoverSmoothLevelAction
import Langlands.Covering.CentralCoverSmoothRightTranslation
import Langlands.Global.AdelicPositiveImageClosed

/-! # Smooth restriction to an adelic pullback covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter NumberField Set Topology
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine H.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (q : H ⟶ G)

local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F H G q)
local notation "E₁" => CoverPullback π j
local notation "a" => coverPullbackToAmbient π j
local notation "p" => coverPullbackProjection π j

/-- Restriction of a right translate to the pullback group, as a linear map of functions. -/
def coverPullbackRestriction (t : E) : (E → ℂ) →ₗ[ℂ] (E₁ → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun x => a x * t)

omit [IsAffine G.X.left] [IsAffine H.X.left] [TopologicalSpace E] [IsTopologicalGroup E] in
@[simp]
theorem coverPullbackRestriction_apply (t : E) (f : E → ℂ) (x : E₁) :
    coverPullbackRestriction q t f x = f (a x * t) := rfl

/-- The level that fixes restricted functions after right translation by `t`. -/
def coverPullbackLevel (t : E) (L : Subgroup E) : Subgroup E₁ :=
  L.comap ((MulAut.conj t⁻¹).toMonoidHom.comp a)

variable [IsClosedImmersion q.hom.hom.left]

theorem isFiniteLevelSubgroup_coverPullbackLevel (t : E) {L : Subgroup E}
    (hL : IsFiniteLevelSubgroup π L) :
    IsFiniteLevelSubgroup p (coverPullbackLevel (π := π) q t L) := by
  let c : E₁ →* E := (MulAut.conj t⁻¹).toMonoidHom.comp a
  let J := H.affinePointsTarget q (CommAlgCat.of F (InfiniteAdeleRing F))
  let b := infinite F G (π t)
  have hc (x : E₁) : c x = t⁻¹ * a x * t := by simp [c]
  have hj : Function.Injective J :=
    (GroupScheme.isEmbedding_affinePointsTarget H G (CommAlgCat.of F (InfiniteAdeleRing F)) q).injective
  have hInf (x : E₁) : infinite F G (π (c x)) = b⁻¹ * J (infinite F H (p x)) * b := by
    simp only [hc, map_mul, map_inv, coverPullback_commutes]
    exact congrArg (fun y => b⁻¹ * y * b) (infinite_map' q (p x))
  refine ⟨fun x hx => ?_, ?_⟩
  · have hcx : c x ∈ L := hx
    apply hj
    rw [map_one]
    calc
      _ = b * infinite F G (π (c x)) * b⁻¹ := by rw [hInf]; group
      _ = 1 := by rw [hL.1 _ hcx, mul_one, mul_inv_cancel]
  · obtain ⟨V, hV, hVlevel⟩ := hL.2
    have hcCont : Continuous c := by
      simp only [show (c : E₁ → E) = fun x => t⁻¹ * a x * t from funext hc]
      exact (continuous_const.mul (continuous_coverPullbackToAmbient π j)).mul continuous_const
    have hc₁ : Tendsto c (𝓝 1) (𝓝 1) := hcCont.tendsto' 1 1 (map_one c)
    refine ⟨c ⁻¹' V, hc₁ hV, fun x hx hxInf => hVlevel _ hx ?_⟩
    rw [hInf, hxInf, map_one, mul_one, inv_mul_cancel]

theorem isCompact_coverPullbackLevel (hπ : IsFiniteCentralCovering π) (t : E) {L : Subgroup E}
    (hL : IsCompact (L : Set E)) : IsCompact (coverPullbackLevel (π := π) q t L : Set E₁) := by
  let := hπ.t2Space
  let c : E₁ →* E := (MulAut.conj t⁻¹).toMonoidHom.comp a
  have hc (x : E₁) : c x = t⁻¹ * a x * t := by simp [c]
  have hcCont : Continuous c := by
    simp only [show (c : E₁ → E) = fun x => t⁻¹ * a x * t from funext hc]
    exact (continuous_const.mul (continuous_coverPullbackToAmbient π j)).mul continuous_const
  let C := (fun x : E => t * x * t⁻¹) '' (L : Set E)
  have hC : IsCompact C := hL.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hImage : IsCompact (j ⁻¹' (π '' C)) :=
    (AdelicGroupPoints.isClosedEmbedding_map F H G q).isCompact_preimage
      (hC.image hπ.isCoveringMap.continuous)
  have hp := coverPullback (π := π) q hπ
  refine (hp.isProperMap.isCompact_preimage hImage).of_isClosed_subset
    (hL.isClosed.preimage hcCont) ?_
  intro x hx
  have hxL : c x ∈ L := hx
  refine ⟨a x, ⟨c x, hxL, ?_⟩, coverPullback_commutes π j x⟩
  rw [hc]
  group

omit [IsTopologicalGroup E] [IsClosedImmersion q.hom.hom.left] in
private theorem coverPullback_slice (t : E) {f : E → ℂ} {x : E₁}
    {g : InfinitePlotSmoothFunctions F G}
    (hg : IsArchimedeanSlice π (fun e => f (e * t)) (a x) g.val) :
    IsArchimedeanSlice p (coverPullbackRestriction q t f) x (plotSmoothPullback q g).val := by
  have ha : Tendsto a (𝓝 1) (𝓝 1) :=
    (continuous_coverPullbackToAmbient π j).tendsto' 1 1 (map_one a)
  filter_upwards [ha hg] with e he y hy
  change f (a (x * e) * t) = g.val (H.affinePointsTarget q (CommAlgCat.of F (InfiniteAdeleRing F)) y)
  rw [map_mul]
  apply he
  rw [coverPullback_commutes, hy]
  exact map_ofInfinite q y

variable {d m : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hH : SmoothOfRelativeDimension m H.X.hom)
  (hcG : AdelicDifferentialCommutator F G hG) (hcH : AdelicDifferentialCommutator F H hH)

/-- Translated restriction to the pullback has a common pulled-back level and intertwines
the archimedean differential action with the enveloping map of the group morphism. -/
def CoverPullbackRestrictionStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹IsClosedImmersion q.hom.hom.left›
  ∀ (hπ : IsFiniteCentralCovering π) (t : E) (L : Subgroup E) (hL : IsFiniteLevelSubgroup π L),
    IsFiniteLevelSubgroup p (coverPullbackLevel (π := π) q t L) ∧
    (IsCompact (L : Set E) → IsCompact (coverPullbackLevel (π := π) q t L : Set E₁)) ∧
    ∀ f : coverSmoothLevel π L,
    let f₁ := coverPullbackRestriction (π := π) q t f.val
    IsRightInvariantUnder (coverPullbackLevel q t L) f₁ ∧
    ∃ hf₁ : IsSmoothFunction p f₁,
      ∀ (D : AdelicEnvelopingAlgebra F H hH) (x : E₁),
        coverEnvelopingValue hcH hf₁ D x =
          coverEnvelopingValue hcG
            ((isSmoothFunction_of_coverSmoothLevel hL f).rightTranslate hπ t)
            (pointEnvelopingMap F hH hG q D) (a x)

set_option maxHeartbeats 850000 in
theorem coverPullbackRestriction_smooth :
    CoverPullbackRestrictionStatement (π := π) q hG hH hcG hcH := by
  intro hπ t L hL
  have hp := coverPullback (π := π) q hπ
  have hL₁ := isFiniteLevelSubgroup_coverPullbackLevel q t hL
  refine ⟨hL₁, isCompact_coverPullbackLevel q hπ t, fun f => ?_⟩
  let hf := (isSmoothFunction_of_coverSmoothLevel hL f).rightTranslate hπ t
  let f₁ := coverPullbackRestriction (π := π) q t f.val
  have hFix : IsRightInvariantUnder (coverPullbackLevel q t L) f₁ := by
    intro y hy x
    change (MulAut.conj t⁻¹) (a y) ∈ L at hy
    change f.val (a (x * y) * t) = f.val (a x * t)
    rw [show a (x * y) * t = (a x * t) * (MulAut.conj t⁻¹) (a y) by
      rw [map_mul]; simp only [MulAut.conj_apply, inv_inv]; group]
    exact f.property.2.2 _ hy _
  have hf₁ : IsSmoothFunction p f₁ :=
    ⟨hf.1.comp (continuous_coverPullbackToAmbient π j), (fun x => by
      obtain ⟨g, hg⟩ := hf.2.1 (a x)
      exact ⟨_, coverPullback_slice q t hg⟩), coverPullbackLevel q t L, hL₁, hFix⟩
  refine ⟨hFix, hf₁, fun D x => ?_⟩
  obtain ⟨g, hg⟩ := hf.2.1 (a x)
  rw [coverEnvelopingValue_of_slice hcH hp hf₁ D (coverPullback_slice q t hg),
    coverEnvelopingValue_of_slice hcG hπ hf _ hg]
  have h := congrArg (fun h : InfinitePlotSmoothFunctions F H => h.val 1)
    (pointPullback_envelopingAction hH hG hcH hcG q D g)
  rw [← h]
  change (plotSmoothEnvelopingAction F G hG hcG (pointEnvelopingMap F hH hG q D) g).val
    (H.affinePointsTarget q (CommAlgCat.of F (InfiniteAdeleRing F)) 1) = _
  rw [map_one]

end Langlands.Covering.CentralCover
