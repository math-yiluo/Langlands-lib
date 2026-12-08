import Langlands.Representation.NormalizedIntertwining.BlockDiagonalCharts
import Langlands.Representation.NormalizedIntertwining.CompactChartRange
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus

/-!
# The rational family of a block-diagonal operator built in stages

From rational families of the inner permutations, induction in stages builds a rational family
for the block-diagonal permutation of the flattened blocks: its numerator induces the inner
numerators, its denominator is the product of the inner denominators. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (σ : ∀ g, Equiv.Perm (Fin (S g).length))

local notation "e" => B.flattenBlockEquiv S
local notation "w" => blockDiagonalPermutation B S σ

/-- The inner parameters of a flattened parameter. -/
def unflatParameter (u' : Fin (B.flatten S).length → ℂ) : ∀ g, Fin (S g).length → ℂ :=
  fun g j => u' (e ⟨g, j⟩)

theorem flatParameter_unflat (u' : Fin (B.flatten S).length → ℂ) :
    flatParameter B S (unflatParameter B S u') = u' := by
  funext k
  change u' (e ⟨((B.flattenBlockEquiv S).symm k).1, ((B.flattenBlockEquiv S).symm k).2⟩) = u' k
  rw [Sigma.eta, Equiv.apply_symm_apply]

/-- The source at `u'` as the source at the flattened inner parameters. -/
def familyCastIn (u' : Fin (B.flatten S).length → ℂ) :
    letI := T.topology
    (induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) u').representation.Equiv
      (induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
        (flatParameter B S (unflatParameter B S u'))).representation :=
  inducedCast T rfl HEq.rfl (heq_of_eq (flatParameter_unflat B S u').symm)

/-- The target at the flattened inner parameters as the target at `u'`. -/
def familyCastOut (u' : Fin (B.flatten S).length → ℂ) :
    letI := T.topology
    (induced T (permutedShape (B.flatten S) w) (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ))
        (permutedParameter w (flatParameter B S (unflatParameter B S u')))).representation.Equiv
      (induced T (permutedShape (B.flatten S) w) (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ))
        (permutedParameter w u')).representation :=
  inducedCast T rfl HEq.rfl (heq_of_eq (congrArg (permutedParameter w) (flatParameter_unflat B S u')))

variable (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))

/-- The numerator in stages: induce the inner numerators and identify through induction in
stages. -/
def stagesNumerator (u' : Fin (B.flatten S).length → ℂ) :
    InducedMap T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) u'
      (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ)) (permutedParameter w u') :=
  letI := T.topology
  let v := unflatParameter B S u'
  (familyCastOut T B S δ σ u').toIntertwiningMap.comp
    ((blockDiagonalTargetCast T B S δ σ v).toIntertwiningMap.comp
      ((coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))).toIntertwiningMap.comp
        ((inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
            (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
            (fun g => (Q g).num (v g)) 0).comp
          ((coarseStagesEquiv T B S δ v).symm.toIntertwiningMap.comp
            (familyCastIn T B S δ u').toIntertwiningMap))))

/-- A linear projection of the compact chart onto the compact restrictions of sections. -/
def chartRangeProjection {N' : ℕ} (D : BlockShape N') (π : Blocks.{uF, uV} T D) :
    CompactChart T D π →ₗ[ℂ] CompactChart T D π :=
  (chartRange T D π).subtype.comp
    (Submodule.projectionOnto (chartRange T D π)
      (Classical.choose (Submodule.exists_isCompl (chartRange T D π)))
      (Classical.choose_spec (Submodule.exists_isCompl (chartRange T D π))))

theorem chartRangeProjection_apply {N' : ℕ} (D : BlockShape N') (π : Blocks.{uF, uV} T D)
    {φ : CompactChart T D π} (hφ : φ ∈ chartRange T D π) :
    chartRangeProjection T D π φ = φ := by
  change ((Submodule.projectionOnto (chartRange T D π) _ _ φ : chartRange T D π) :
    CompactChart T D π) = φ
  rw [show φ = ((⟨φ, hφ⟩ : chartRange T D π) : CompactChart T D π) from rfl,
    Submodule.projectionOnto_apply_left]

/-- Evaluation of a chart vector at the identity of the maximal compact subgroup. -/
def chartEvalOne {N' : ℕ} (D : BlockShape N') (π : Blocks.{uF, uV} T D) :
    CompactChart T D π →ₗ[ℂ] BlockTensor T D π :=
  LinearMap.proj (⟨1, (maximalCompact T N').one_mem⟩ : maximalCompact T N')

/-- The chart action of the inner chart numerators on a double chart, at the identity, regrouped
and transported to the target of the block-diagonal permutation. -/
def innerChartAction (χ : ParameterCharacter T (Fin (B.flatten S).length)) :
    PiTensorProduct ℂ (fun g => CompactChart T (S g) (δ g)) →ₗ[ℂ]
      BlockTensor T (permutedShape (B.flatten S) w) (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ)) :=
  (blockTensorCast T (blockDiagonal_target_shape B S σ)
      (blockDiagonal_target_blocks_heq T B S δ σ)).toLinearMap.comp
    ((Parabolic.flattenCoefficientTensor B (blockDiagonalRefinement B S σ)
        (fun g j => (permutedBlocks (σ g) (δ g) j : Type uV))).toLinearMap.comp
      (PiTensorProduct.map (fun g =>
        (chartEvalOne T (permutedShape (S g) (σ g)) (permutedBlocks (σ g) (δ g))).comp
          ((Q g).chartNumerator (projectCharacter T B S g χ)))))

/-- The chart numerator of the family in stages. -/
def stagesChartNumerator (χ : ParameterCharacter T (Fin (B.flatten S).length)) :
    CompactChart T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) →ₗ[ℂ]
      CompactChart T (permutedShape (B.flatten S) w)
        (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ)) :=
  (LinearMap.compLeft (innerChartAction T B S δ σ Q χ) (maximalCompact T N)).comp
    ((stagesForwardChart T B S δ).comp
      (chartRangeProjection T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
theorem stagesTensorEvaluation_map_num (u' : Fin (B.flatten S).length → ℂ)
    (Z : BlockTensor T B (innerBlocks T B S δ (unflatParameter B S u'))) :
    stagesTensorEvaluation T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g))
        (fun g => permutedParameter (σ g) (unflatParameter B S u' g)) 1
        (PiTensorProduct.map (fun g => ((Q g).num (unflatParameter B S u' g)).toLinearMap) Z) =
      Parabolic.flattenCoefficientTensor B (blockDiagonalRefinement B S σ)
          (fun g j => (permutedBlocks (σ g) (δ g) j : Type uV))
        (PiTensorProduct.map (fun g =>
          (chartEvalOne T (permutedShape (S g) (σ g)) (permutedBlocks (σ g) (δ g))).comp
            ((Q g).chartNumerator (projectCharacter T B S g (parameterPoint T u'))))
          (innerChartTensor T B S δ (unflatParameter B S u') Z)) := by
  let STE := stagesTensorEvaluation T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g))
    (fun g => permutedParameter (σ g) (unflatParameter B S u' g)) 1
  let MQ := PiTensorProduct.map (fun g => ((Q g).num (unflatParameter B S u' g)).toLinearMap)
  let E' := Parabolic.flattenCoefficientTensor B (blockDiagonalRefinement B S σ)
    (fun g j => (permutedBlocks (σ g) (δ g) j : Type uV))
  let MC := PiTensorProduct.map (fun g =>
    (chartEvalOne T (permutedShape (S g) (σ g)) (permutedBlocks (σ g) (δ g))).comp
      ((Q g).chartNumerator (projectCharacter T B S g (parameterPoint T u'))))
  have h : STE.comp MQ =
      E'.toLinearMap.comp (MC.comp (innerChartTensor T B S δ (unflatParameter B S u'))) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro φ
    change STE (MQ (PiTensorProduct.tprod ℂ φ)) =
      E' (MC (innerChartTensor T B S δ (unflatParameter B S u') (PiTensorProduct.tprod ℂ φ)))
    rw [PiTensorProduct.map_tprod, stagesTensorEvaluation_tprod]
    change _ = E' (MC (PiTensorProduct.map _ (PiTensorProduct.tprod ℂ φ)))
    rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
    congr 2
    funext g
    rw [LinearMap.comp_apply, projectCharacter_parameterPoint]
    exact congrFun ((Q g).chart (unflatParameter B S u' g) (φ g))
      ⟨1, (maximalCompact T (B.size g)).one_mem⟩
  exact LinearMap.congr_fun h Z

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- The chart identity of the numerator in stages. -/
theorem stagesNumerator_chart (u' : Fin (B.flatten S).length → ℂ)
    (f : induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) u') :
    compactRestriction (stagesNumerator T B S δ σ Q u' f) =
      stagesChartNumerator T B S δ σ Q (parameterPoint T u') (compactRestriction f) := by
  let := T.topology
  let v := unflatParameter B S u'
  let f₁ := familyCastIn T B S δ u' f
  let F' := (coarseStagesEquiv T B S δ v).symm f₁
  have hcr₁ : compactRestriction f₁ = compactRestriction f :=
    funext fun k => inducedCast_eval T rfl HEq.rfl _ f k
  have hproj : chartRangeProjection T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (compactRestriction f) = compactRestriction f :=
    chartRangeProjection_apply T _ _ (compactRestriction_mem_chartRange f)
  have hdc : stagesForwardChart T B S δ (compactRestriction f) = doubleChart T B S δ v F' := by
    rw [← hcr₁]
    exact (doubleChart_stages T B S δ v f₁).symm
  funext k
  change inducedEval (stagesNumerator T B S δ σ Q u' f) k =
    innerChartAction T B S δ σ Q (parameterPoint T u')
      (stagesForwardChart T B S δ (chartRangeProjection T (B.flatten S)
        (Parabolic.flattenedSmoothFamily F T B S δ) (compactRestriction f)) k)
  rw [hproj, hdc]
  have h1 := inducedCast_eval T rfl HEq.rfl
    (heq_of_eq (congrArg (permutedParameter w) (flatParameter_unflat B S u')))
    (blockDiagonalTargetCast T B S δ σ v
      (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))
        (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
          (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
          (fun g => (Q g).num (v g)) 0 F'))) k
  refine h1.trans ?_
  rw [blockDiagonalTargetCast, inducedCast_eval, coarseStagesEquiv_eval, flattenInnerEvaluation_eq,
    inducedEval_inducedBlockMap]
  exact congrArg (blockTensorCast T (blockDiagonal_target_shape B S σ)
    (blockDiagonal_target_blocks_heq T B S δ σ))
    (stagesTensorEvaluation_map_num T B S δ σ Q u' (inducedEval F' k))

theorem stagesForwardChart_range_finite
    (ψ : CompactChart T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)) :
    (Set.range (stagesForwardChart T B S δ ψ)).Finite := by
  let := T.topology
  let r : induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (flatParameter B S (fun _ _ => 0)) →ₗ[ℂ]
      CompactChart T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) := compactRestriction
  let F₀ := (coarseStagesEquiv T B S δ (fun _ _ => 0)).symm (r.leftInverse ψ)
  have h : stagesForwardChart T B S δ ψ =
      (innerChartTensor T B S δ (fun _ _ => 0)) ∘ compactRestriction F₀ := rfl
  rw [h, Set.range_comp]
  exact (compactRestriction_range_finite F₀).image _

set_option maxHeartbeats 1000000 in
theorem stagesChartNumerator_polynomial :
    letI := T.topology
    Plancherel.UnramifiedOperatorFamily.IsPolynomialOperatorOn
      (Set.univ : Set (Plancherel.unramifiedCharacters (parameterNorms T (Fin (B.flatten S).length))))
      (fun χ => stagesChartNumerator T B S δ σ Q χ.val) := by
  let := T.topology
  intro φ
  have hg (g : Fin B.length) : Plancherel.UnramifiedOperatorFamily.IsPolynomialOperatorOn
      (Set.univ : Set (Plancherel.unramifiedCharacters (parameterNorms T (Fin (B.flatten S).length))))
      (fun χ => (chartEvalOne T (permutedShape (S g) (σ g)) (permutedBlocks (σ g) (δ g))).comp
        ((Q g).chartNumerator (projectCharacter T B S g χ.val))) := by
    have h := Unnormalized.IsPolynomialOperatorOn.pullback
      (h := blockParameterInclusion T B S g) (hh := blockParameterInclusion_mem_kernel T B S g)
      (U' := Set.univ) (fun _ _ => Set.mem_univ _) (Q g).chartNumerator_polynomial
    exact h.postcomp _
  have hA := (Plancherel.UnramifiedOperatorFamily.IsPolynomialOperatorOn.piTensorMap hg).postcomp
    ((blockTensorCast T (blockDiagonal_target_shape B S σ)
      (blockDiagonal_target_blocks_heq T B S δ σ)).toLinearMap.comp
      (Parabolic.flattenCoefficientTensor B (blockDiagonalRefinement B S σ)
        (fun g j => (permutedBlocks (σ g) (δ g) j : Type uV))).toLinearMap)
  exact Plancherel.UnramifiedOperatorFamily.IsPolynomialOn.comp_finiteRange
    (stagesForwardChart_range_finite T B S δ _) hA

/-- The denominator in stages: the product of the inner denominators, each in its own inner
parameters. -/
def stagesDenominator : RegularFunction T (Fin (B.flatten S).length) :=
  letI := T.topology
  ∏ g, Unnormalized.regularPullback (parameterNorms T (Fin (S g).length))
    (parameterNorms T (Fin (B.flatten S).length)) (blockParameterInclusion T B S g)
    (blockParameterInclusion_mem_kernel T B S g) (Q g).den

theorem regularEval_stagesDenominator (u' : Fin (B.flatten S).length → ℂ) :
    regularEval T (stagesDenominator T B S δ σ Q) u' =
      ∏ g, (Q g).denAt (unflatParameter B S u' g) := by
  rw [stagesDenominator, regularEval_prod]
  refine Finset.prod_congr rfl fun g _ => ?_
  change (Q g).den.val (projectCharacter T B S g (parameterPoint T u')) = _
  rw [projectCharacter_parameterPoint]
  rfl

theorem unflat_flatParameter (t : ∀ g, Fin (S g).length → ℂ) :
    unflatParameter B S (flatParameter B S t) = t := by
  funext g j
  have key : ∀ q : (i : Fin B.length) × Fin (S i).length, q = ⟨g, j⟩ → t q.1 q.2 = t g j := by
    rintro q rfl
    rfl
  exact key _ (Equiv.symm_apply_apply _ _)

/-- The rational family of the block-diagonal operator built in stages from the inner families. -/
def stagesFamily :
    RationalFamily (Parabolic.flattenedSmoothFamily F T B S δ)
      (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ)) id (permutedParameter w) where
  den := stagesDenominator T B S δ σ Q
  den_ne_zero := by
    choose t ht using fun g => (Q g).den_ne_zero
    refine ⟨flatParameter B S t, ?_⟩
    rw [regularEval_stagesDenominator, unflat_flatParameter]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => ht g
  chartNumerator := stagesChartNumerator T B S δ σ Q
  chartNumerator_polynomial := stagesChartNumerator_polynomial T B S δ σ Q
  num := stagesNumerator T B S δ σ Q
  chart := stagesNumerator_chart T B S δ σ Q

theorem stagesFamily_denAt (u' : Fin (B.flatten S).length → ℂ) :
    (stagesFamily T B S δ σ Q).denAt u' = ∏ g, (Q g).denAt (unflatParameter B S u' g) :=
  regularEval_stagesDenominator T B S δ σ Q u'

theorem stagesFamily_isRegularAt (u : ∀ g, Fin (S g).length → ℂ)
    (hQ : ∀ g, (Q g).IsRegularAt (u g)) :
    (stagesFamily T B S δ σ Q).IsRegularAt (flatParameter B S u) := by
  change (stagesFamily T B S δ σ Q).denAt (flatParameter B S u) ≠ 0
  rw [stagesFamily_denAt, unflat_flatParameter]
  exact Finset.prod_ne_zero_iff.mpr fun g _ => hQ g

end Langlands.NormalizedIntertwining
