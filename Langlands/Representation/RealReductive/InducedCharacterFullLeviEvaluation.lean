import Langlands.Representation.RealReductive.InducedCharacterFullLevi
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InductionSmoothing

/-! # Evaluation of normalized induction for the full Levi -/

noncomputable section

open Filter MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (hP : P.leviSubgroup = ⊤)

private def fullLeviCompactInclusion : R.maximalCompact →* P.zeroLeviSubgroup :=
  Subgroup.inclusion (P.zeroLeviSubgroup_eq_zeroGroup_of_leviSubgroup_eq_top hP ▸
    R.maximalCompact_le_zeroGroup)

private def fullLeviOrbit : δ.Space →ₗ[ℂ] C(R.maximalCompact, δ.Space) where
  toFun x := ⟨fun k => δ.action (P.fullLeviCompactInclusion hP k)⁻¹ x, by
    have hc : Continuous (P.fullLeviCompactInclusion hP) :=
      continuous_subtype_val.subtype_mk _
    exact δ.continuous_action.comp (hc.inv.prodMk continuous_const)⟩
  map_add' x y := ContinuousMap.ext fun k => (δ.action (P.fullLeviCompactInclusion hP k)⁻¹).map_add x y
  map_smul' c x := ContinuousMap.ext fun k => (δ.action (P.fullLeviCompactInclusion hP k)⁻¹).map_smul c x

private theorem fullLeviOrbit_covariant (x : δ.Space) :
    P.IsCompactCovariant δ (P.fullLeviOrbit δ hP x) := by
  intro k m hk hm
  change δ.action (P.fullLeviCompactInclusion hP (k * ⟨m, hk⟩))⁻¹ x =
    δ.action (⟨m, hm⟩ : P.zeroLeviSubgroup)⁻¹ (δ.action (P.fullLeviCompactInclusion hP k)⁻¹ x)
  rw [map_mul, mul_inv_rev, map_mul]
  rfl

private def fullLeviInductionIsometry (hδ : δ.IsUnitary) :
    δ.Space →ₗᵢ[ℂ] P.normalizedInductionSpace δ ν where
  toLinearMap := ((ContinuousMap.toLp 2 R.maximalCompactHaar ℂ).toLinearMap.comp
    (P.fullLeviOrbit δ hP)).codRestrict (P.normalizedInductionSpace δ ν)
      (fun x => P.toLp_mem_normalizedInductionSpace δ ν (P.fullLeviOrbit_covariant δ hP x))
  norm_map' x := by
    let F := P.fullLeviOrbit δ hP x
    change ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ F‖ = ‖x‖
    have hnorm (k : R.maximalCompact) : ‖F k‖ = ‖x‖ := by
      change ‖δ.action (P.fullLeviCompactInclusion hP k)⁻¹ x‖ = ‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hδ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp
        (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) F),
      eLpNorm_congr_norm_ae (g := fun _ => x) F.continuous.aestronglyMeasurable
        aestronglyMeasurable_const (Eventually.of_forall hnorm),
      eLpNorm_const' x (by norm_num) (by norm_num)]
    simp

private theorem fullLeviInductionIsometry_apply_eval (hδ : δ.IsUnitary)
    (F : P.normalizedInductionSmooth δ ν) :
    P.fullLeviInductionIsometry δ ν hP hδ (F.1 1) = P.normalizedInductionEmbed δ ν F := by
  apply Subtype.ext
  change ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.fullLeviOrbit δ hP (F.1 1)) =
    ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.normalizedInductionCompactRestriction δ ν F)
  congr 1
  ext k
  let m := P.fullLeviCompactInclusion hP k
  change δ.action m⁻¹ (F.1 1) = F.1 (k : G)
  have hm : (⟨(k : G), m.property⟩ : P.zeroLeviSubgroup) = m := Subtype.ext rfl
  simpa only [one_mul, hm] using
    (P.apply_mul_of_mem_normalizedInductionSmooth F.property 1 (k : G) m.property).symm

/-- In the full Levi case, the inverse of evaluation at `1` sends a vector `x` to the class of
`k ↦ δ(k⁻¹)x` in the compact picture. -/
def fullLeviInductionEquiv (hδ : δ.IsUnitary) :
    δ.Space ≃ₗᵢ[ℂ] P.normalizedInductionSpace δ ν := by
  let e := P.fullLeviInductionIsometry δ ν hP hδ
  refine LinearIsometryEquiv.ofSurjective e fun y => ?_
  have hclosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (P.normalizedInductionEmbed δ ν) ⊆ Set.range e := by
    rintro _ ⟨F, rfl⟩
    exact ⟨F.1 1, P.fullLeviInductionIsometry_apply_eval δ ν hP hδ F⟩
  have hy := closure_mono hsub (P.denseRange_normalizedInductionEmbed δ ν y)
  change y ∈ Set.range e
  rwa [← hclosed.closure_eq]

theorem fullLeviInductionEquiv_symm_embed (hδ : δ.IsUnitary)
    (F : P.normalizedInductionSmooth δ ν) :
    (P.fullLeviInductionEquiv δ ν hP hδ).symm (P.normalizedInductionEmbed δ ν F) = F.1 1 := by
  apply (P.fullLeviInductionEquiv δ ν hP hδ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (P.fullLeviInductionIsometry_apply_eval δ ν hP hδ F).symm

/-- Evaluation at `1` intertwines the induced action on the ambient zero group with the inducing
action on the zero Levi. -/
theorem fullLeviInductionEquiv_symm_action (hδ : δ.IsUnitary) (g : R.zeroGroup)
    (x : P.normalizedInductionSpace δ ν) :
    (P.fullLeviInductionEquiv δ ν hP hδ).symm ((P.normalizedInduction δ ν).action (g : G) x) =
    δ.action (P.fullLeviZeroGroupEquiv hP g) ((P.fullLeviInductionEquiv δ ν hP hδ).symm x) := by
  let e := (P.fullLeviInductionEquiv δ ν hP hδ).symm
  have h (F : P.normalizedInductionSmooth δ ν) :
      e ((P.normalizedInduction δ ν).action (g : G) (P.normalizedInductionEmbed δ ν F)) =
        δ.action (P.fullLeviZeroGroupEquiv hP g) (e (P.normalizedInductionEmbed δ ν F)) := by
    dsimp only [e]
    rw [P.normalizedInduction_action_embed, P.fullLeviInductionEquiv_symm_embed,
      P.fullLeviInductionEquiv_symm_embed, P.normalizedInductionTranslation_apply, mul_one]
    let m := P.fullLeviZeroGroupEquiv hP g
    change F.1 (↑(m⁻¹ : P.zeroLeviSubgroup) : G) = δ.action m (F.1 1)
    have hm : (⟨↑(m⁻¹ : P.zeroLeviSubgroup), m⁻¹.property⟩ : P.zeroLeviSubgroup) = m⁻¹ :=
      Subtype.ext rfl
    simpa only [one_mul, hm, inv_inv] using
      P.apply_mul_of_mem_normalizedInductionSmooth F.property 1 (↑(m⁻¹ : P.zeroLeviSubgroup) : G)
        m⁻¹.property
  exact congrFun ((P.denseRange_normalizedInductionEmbed δ ν).equalizer
    (e.continuous.comp ((P.normalizedInduction δ ν).action (g : G)).continuous)
    ((δ.action (P.fullLeviZeroGroupEquiv hP g)).continuous.comp e.continuous) (funext h)) x

end Langlands.RealReductive.ParabolicPair
