import Langlands.Representation.RealReductive.CartanFourierCoefficientStatement
import Langlands.Representation.RealReductive.EllipticCartanCompactRootStabilizer
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.RankOneParabolicCompact
import Langlands.Representation.RealReductive.RhoCoverDifferentialExistence

/-! # Compact roots of a noncentral Levi in split rank at most one -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

private theorem zeroLieInclusion_mem_realKAlgebra (hI : R.IsInnerType)
    (hK : R.zeroGroup ≤ R.maximalCompact) (Y : (R.zeroReductive hI).lieAlgebra) :
    R.zeroLieInclusion hI Y ∈ R.realKAlgebra := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let X := R.zeroLieInclusion hI Y
  let u : ℝ → 𝔸 := fun t => R.toUnits (R.exp (t • X))
  have hu : HasDerivAt u (X : 𝔸) 0 := R.hasDerivAt_toUnits_exp_smul X
  have hu₀ : u 0 = 1 := by simp [u]
  have hd : HasDerivAt (fun t => R.dagger (u t)) (R.dagger (X : 𝔸)) 0 :=
    R.dagger.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hu
  have hp := hd.fun_mul hu
  have he : (fun t => R.dagger (u t) * u t) = fun _ => (1 : 𝔸) := by
    funext t
    apply (R.mem_maximalCompact_iff_dagger_mul_self _).mp
    apply hK
    rw [← show R.zeroLieInclusion hI (t • Y) = t • X from map_smul _ _ _,
      ← R.coe_exp_zeroReductive hI]
    exact ((R.zeroReductive hI).exp (t • Y)).property
  have hd₁ : R.dagger.linear 1 = 1 := R.dagger.map_one
  rw [he, hu₀, hd₁, mul_one, one_mul] at hp
  exact R.mem_realKAlgebra.mpr
    (eq_neg_of_add_eq_zero_left (hp.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸))))

/-- Every root is compact when the zero group lies in the maximal compact subgroup. -/
theorem isCompactRoot_of_zeroGroup_le_maximalCompact (hI : R.IsInnerType)
    (hK : R.zeroGroup ≤ R.maximalCompact) {𝔟 : LieSubalgebra ℝ R.lieAlgebra}
    {α : 𝔟 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔟 α) : R.IsCompactRoot 𝔟 α := by
  have hImage (W : (R.zeroReductive hI).complexLieAlgebra) :
      R.complexZeroLieInclusion hI W ∈ R.kAlgebra.toSubmodule := by
    induction W using TensorProduct.inductionOn with
    | tmul a Y =>
      rw [R.complexZeroLieInclusion_tmul, R.kAlgebra_toSubmodule]
      exact Submodule.tmul_mem_baseChange_of_mem _
        (zeroLieInclusion_mem_realKAlgebra hI hK Y)
    | add W V hW hV => rw [map_add]; exact Submodule.add_mem _ hW hV
  obtain ⟨Y, hY⟩ : ∃ Y : 𝔟, α Y ≠ 0 := by
    by_contra! h
    exact hα.1 (LinearMap.ext h)
  refine ⟨hα, fun V hV => ?_⟩
  obtain ⟨V₀, hV₀⟩ := R.exists_sub_complexZeroLieInclusion_mem_center hI V
  let U := (1 : ℂ) ⊗ₜ[ℝ] R.lieZeroProjection hI Y
  have hUV := (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp hV₀
    (R.complexZeroLieInclusion hI U)
  rw [lie_sub, sub_eq_zero] at hUV
  have he : R.complexZeroLieInclusion hI ((α Y)⁻¹ • ⁅U, V₀⁆) = V := by
    rw [map_smul, R.complexZeroLieInclusion_lie, ← hUV, ← R.lie_tmul_eq_lie_complexZeroLieInclusion,
      (R.mem_rootSpace 𝔟).mp hV Y, smul_smul, inv_mul_cancel₀ hY, one_smul]
  rw [← he]
  exact hImage _

end RealReductiveGroup

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "L" => P.leviGroup

/-- An eligible genuine character of an elliptic Cartan cover of a noncentral
rank-one Levi has a regular differential. -/
theorem exists_regularRhoCoverDifferential_of_noncentral_splitRankAtMostOne
    (hRank : R.HasSplitRankAtMostOne) (hP : R.lieSplitComponent < P.splitLiePart.toSubmodule)
    (hconn : (L).IsConnectedRealPoints) {𝔟 : LieSubalgebra ℝ (L).lieAlgebra}
    (h𝔟 : (L).IsEllipticCartan 𝔟) {Φ : Finset (𝔟 →ₗ[ℝ] ℂ)}
    (hΦ : (L).IsCartanPositiveSystem 𝔟 Φ) {η : (L).rhoCover 𝔟 Φ →* ℂˣ}
    (hη : (L).IsGenuineRhoCoverCharacter 𝔟 Φ η)
    (hNo : ¬ (L).HasNegativeImaginaryStabilizer 𝔟 Φ η) :
    ∃ lam : 𝔟 →ₗ[ℝ] ℂ, (L).IsRhoCoverDifferential 𝔟 Φ η lam ∧
      (L).IsRegularParameter 𝔟 lam := by
  let hI := connectedRealPointsInnerType 𝔸 P.leviSubgroup L hconn
  have hK : (L).zeroGroup ≤ (L).maximalCompact := by
    intro g hg
    rw [P.leviGroup_maximalCompact]
    exact P.zeroLeviSubgroup_le_maximalCompact_of_splitRankAtMostOne hRank hP
      ⟨g.property, hg⟩
  obtain ⟨lam, hlam⟩ := (L).exists_isRhoCoverDifferential hconn h𝔟.1 hΦ hη.1
  refine ⟨lam, hlam, fun α hα hSingular => hNo ?_⟩
  exact RealReductiveGroup.exists_negative_rhoCoverWeylStabilizer_of_compactRoot hconn hI
    h𝔟 hΦ hη hlam ((L).isCompactRoot_of_zeroGroup_le_maximalCompact hI hK hα) hSingular

end ParabolicPair

end Langlands.RealReductive
