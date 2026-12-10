import Langlands.Representation.Archimedean.CoverInductionInStagesContinuity

/-! # Intertwining for induction in stages on a finite central cover -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (h : P.IsMinimalRefinement S)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : S.coverM p →* (W →L[ℂ] W)) (hp : IsFiniteCentralCover p)
  [CompactSpace ↥(P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {η : (zeroLeviRefinement h).ComplexDual} (σ : P.coverM p →* (V →L[ℂ] V))
  (J : (zeroLeviRefinement h).inducedSmooth (subgroupCover p P.zeroLeviSubgroup)
    (τ.comp (coverMRefinementInclusion p h)) η →ₗ[ℂ] V)
  (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
  (hB : ∀ F, ‖J F‖ ≤ C * ‖fun i : I =>
    coverInducedSectionRightWord (subgroupCover p P.zeroLeviSubgroup) (zeroLeviRefinement h)
      (τ.comp (coverMRefinementInclusion p h)) η i.val F‖)
  (hJ : ∀ (l : P.zeroLeviSubgroup.comap p) F,
    J ((zeroLeviRefinement h).inducedSectionLeftTranslate (subgroupCover p P.zeroLeviSubgroup)
      (τ.comp (coverMRefinementInclusion p h)) η l F) = σ (show P.coverM p from l) (J F))

/-- The induced Levi map commutes with the ambient left translation at every parameter. -/
theorem refinedLeviInducedMap_leftTranslate (ν : P.ComplexDual) (a : E)
    (F : S.inducedSmooth p τ (refinementParameter h η ν)) :
    refinedLeviInducedMap p h τ hp ν σ J I hB hJ
        (S.inducedSectionLeftTranslate p τ (refinementParameter h η ν) a F) =
      P.inducedSectionLeftTranslate p σ ν a
        (refinedLeviInducedMap p h τ hp ν σ J I hB hJ F) := by
  apply Subtype.ext
  funext g
  change J (restrictRefinedSectionToLevi p h τ hp η ν g
      (S.inducedSectionLeftTranslate p τ (refinementParameter h η ν) a F)) =
    J (restrictRefinedSectionToLevi p h τ hp η ν (a⁻¹ * g) F)
  apply congrArg J
  apply Subtype.ext
  funext l
  exact congrArg F.val (mul_assoc a⁻¹ g (l : E)).symm

set_option maxHeartbeats 1000000 in
/-- The parameter-independent compact map intertwines the lifted maximal compact actions. -/
def refinedLeviCompactIntertwiner :
    (inducedFamilyCompactAction p S τ).IntertwiningMap (inducedFamilyCompactAction p P σ) where
  toLinearMap := refinedLeviCompactMap p h τ hp σ J I hB hJ
  isIntertwining' a := by
    apply LinearMap.ext
    intro v
    let ξ := refinementParameter h η 0
    obtain ⟨F, hF⟩ := exists_realizesInducedFamilyVector_of_minimal p S τ hp
      ((isMinimal_iff_isMinimalParabolicPair S).mp h.1) ξ v
    have hTranslated : RealizesInducedFamilyVector p S τ
        (S.inducedSectionLeftTranslate p τ ξ (a : E) F) (inducedFamilyCompactAction p S τ a v) := by
      funext k
      exact congrFun hF (a⁻¹ * k)
    have hImage := refinedLeviCompactMap_realizes p h τ hp σ J I hB hJ 0 hF
    have hTranslatedImage := refinedLeviCompactMap_realizes
      p h τ hp σ J I hB hJ 0 hTranslated
    rw [refinedLeviInducedMap_leftTranslate] at hTranslatedImage
    apply Subtype.ext
    funext k
    exact (congrFun hTranslatedImage k).symm.trans (congrFun hImage (a⁻¹ * k))

end Langlands.RealReductive.ParabolicPair
