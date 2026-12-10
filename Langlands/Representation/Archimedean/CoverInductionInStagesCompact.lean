import Langlands.Representation.Archimedean.CoverInductionInStagesSmoothness
import Langlands.Representation.Archimedean.CoverInductionParameter

/-!
# Induction in stages in the compact picture

The map on compact restrictions obtained from a Levi intertwiner is independent
of the ambient parameter.
-/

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
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "T" => zeroLeviRefinement h
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "τLevi" => τ.comp (coverMRefinementInclusion p h)

/-- At an ambient compact point the induction-in-stages formula uses only the
compact restriction of the source section. -/
theorem refinedLeviSectionQuotient_eq_on_compact {η : (T).ComplexDual}
    {ν ν' : P.ComplexDual} (J : (T).inducedSmooth q τLevi η →ₗ[ℂ] V)
    {F : S.inducedSmooth p τ (refinementParameter h η ν)}
    {F' : S.inducedSmooth p τ (refinementParameter h η ν')}
    (hF : inducedCompactRestriction p S τ _ F = inducedCompactRestriction p S τ _ F')
    (k : R.coverMaximalCompact p) :
    refinedLeviSectionQuotient p h τ hp ν J F k =
      refinedLeviSectionQuotient p h τ hp ν' J F' k := by
  have hT : IsMinimalParabolicPair (T) :=
    (isMinimal_iff_isMinimalParabolicPair (T)).mp (isMinimal_zeroLeviRefinement h)
  change J (restrictRefinedSectionToLevi p h τ hp η ν k F) =
    J (restrictRefinedSectionToLevi p h τ hp η ν' k F')
  apply congrArg J
  apply (T).inducedCompactRestriction_injective_of_minimal q
    (hp.subgroupCover P.zeroLeviSubgroup) hT τLevi η
  funext l
  have hl := l.property
  change q l.val ∈ P.zeroLevi.maximalCompact at hl
  rw [P.zeroLevi_maximalCompact] at hl
  let l' : R.coverMaximalCompact p := ⟨l.val.val, hl⟩
  exact congrFun hF (k * l')

variable [CompleteSpace V]
  [CompactSpace ↥(P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup))]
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

private noncomputable def refinementCompactEquiv :
    S.inducedSmooth p τ 0 ≃ₗ[ℂ] InducedFamilyCompactPicture p S τ :=
  LinearEquiv.ofInjective (inducedCompactRestriction p S τ 0)
    (S.inducedCompactRestriction_injective_of_minimal p hp
      ((isMinimal_iff_isMinimalParabolicPair S).mp h.1) τ 0)

/-- The linear map on common compact carriers associated to a Levi intertwiner. -/
noncomputable def refinedLeviCompactMap :
    InducedFamilyCompactPicture p S τ →ₗ[ℂ] InducedFamilyCompactPicture p P σ :=
  (inducedCompactRestriction p P σ 0).rangeRestrict.comp
    ((refinedLeviInducedMap p h τ hp 0 σ J I hB hJ).comp
      ((twistInducedSection p S τ hp ((isMinimal_iff_isMinimalParabolicPair S).mp h.1) 0
        (refinementParameter h η 0)).comp (refinementCompactEquiv p h τ hp).symm.toLinearMap))

/-- At each ambient parameter the compact map is realized by applying the induced
Levi map to a realization in the source. -/
theorem refinedLeviCompactMap_realizes (ν : P.ComplexDual)
    {F : S.inducedSmooth p τ (refinementParameter h η ν)}
    {v : InducedFamilyCompactPicture p S τ}
    (hF : RealizesInducedFamilyVector p S τ F v) :
    RealizesInducedFamilyVector p P σ (refinedLeviInducedMap p h τ hp ν σ J I hB hJ F)
      (refinedLeviCompactMap p h τ hp σ J I hB hJ v) := by
  let hS := (isMinimal_iff_isMinimalParabolicPair S).mp h.1
  let F₀ := (refinementCompactEquiv p h τ hp).symm v
  let F' := twistInducedSection p S τ hp hS 0 (refinementParameter h η 0) F₀
  have h₀ : inducedCompactRestriction p S τ 0 F₀ = v.toFun p S τ :=
    LinearEquiv.ofInjective_symm_apply _
      (show LinearMap.range (inducedCompactRestriction p S τ 0) from v)
  have hF' : RealizesInducedFamilyVector p S τ F' v :=
    (inducedCompactRestriction_twist p S τ hp hS 0 _ F₀).trans h₀
  funext k
  exact refinedLeviSectionQuotient_eq_on_compact p h τ hp J (hF.trans hF'.symm) k

end Langlands.RealReductive.ParabolicPair
