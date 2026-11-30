import Langlands.Global.AdelicTruncatedEisensteinFamilyL2ContinuityStatement
import Langlands.Global.AdelicStandardEisensteinCombinationGrowth
import Langlands.Global.AdelicNormOneUniformGrowthFamily
import Langlands.Global.ArthurTruncationLinearL2Bound
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Global.InfiniteAdelicTangentComplexification
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicEisensteinAnalyticSystemReduction
import Langlands.Global.AdelicLocalFinitenessProof
import Langlands.Global.AdelicEisensteinSystemDominationProof
import Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof

/-! # Continuity in `L²` of truncated holomorphic Eisenstein families: proof

* `localTruncatedEisensteinFamilyL2Continuity_of_continuation`: the Fréchet meromorphic
  continuation of Eisenstein series implies `LocalTruncatedEisensteinFamilyL2ContinuityStatement`.
* `localTruncatedEisensteinFamilyL2Continuity`: the proposition, with the continuation supplied by
  the Library. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj ContDiff

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces

set_option maxHeartbeats 1600000 in
/-- Fréchet Eisenstein continuation and the linear form of Arthur's estimate give continuity in
`L²` of truncated holomorphic Eisenstein families in the real coordinates of the parameter. -/
theorem localTruncatedEisensteinFamilyL2Continuity_of_continuation
    (hCont : EisensteinMeromorphicContinuationStatement.{0}) :
    LocalTruncatedEisensteinFamilyL2ContinuityStatement := by
  classical
  intro F _ _ G _ _ T i _ ν hG hi hν K hKmax _ D hρ hK₀ hK N d rho hsmooth hcalc hrho
    μ₁ hμ₁ J q v b E DE hv hb hE hreg n e C hC hCE μQ ΛE
  let : IsAffine G.X.left := hG.affineScheme
  obtain ⟨N', rho', hN', hrho', htransfer⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho hsmooth hcalc
  have hd : d = hG.smoothDimension := (Lie.dimension_eq_of_smoothOfRelativeDimension G hsmooth).symm.trans
    (Lie.dimension_eq_of_smoothOfRelativeDimension G hG.smoothDimension_spec)
  subst d
  let atlas := normOneLieAtlas F G hG
  have hJ : J.roots ⊆ simpleRelativeRoots i ν := fun _ h =>
    (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp J.property h)
  obtain ⟨R, L, hL, w, hcw, hw⟩ := exists_compactGrowthLift_standardEisensteinFamily hG hi hν D
    hJ (hK J) rho' hsmooth hcalc hN' hrho' hCont hKmax v b E DE
    (fun l => (htransfer _ _ _).mp (hv l).1) hb hE hreg e hC hCE
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨c, hc⟩ := exists_normOneTruncation_eLpNorm_le atlas hG hi hν D hK₀ hρ rho' μ₁ hμ₁ hN' hrho'
  refine ⟨c, fun Tp hTp x hx => ?_⟩
  -- One common finite level for the values of the lift and their differences.
  have hS : IsCompact (range w ∪ range (fun z : C × C => w z.1 - w z.2)) :=
    (isCompact_range hcw).union
      (isCompact_range ((hcw.comp continuous_fst).sub (hcw.comp continuous_snd)))
  obtain ⟨⟨K₀, hK₀c, hK₀o, hcr⟩, -⟩ := compactGrowthFamilyNormOne atlas hcalc rho' hN' hrho' R L
    (range w ∪ range (fun z : C × C => w z.1 - w z.2)) hL hS
  obtain ⟨ops, Acst, -, hbound⟩ := hc {Tp}
    (fun β _ => by
      rw [Set.image_singleton]
      exact bddAbove_singleton)
    (fun T' hT' => by
      rw [Set.mem_singleton_iff.mp hT']
      exact hTp) K₀ hK₀c hK₀o R
  -- Each operator of `ops` is dominated by one continuous weighted derivative.
  choose a ha using fun X : NormOneDifferentialWord (normOneLieDim F G hG) =>
    exists_norm_normOneDifferential_le_weightedDerivative atlas hcalc rho' hN' hrho' R L X
  have key (f : UniformGrowthFrechetSpace F G rho' hsmooth hcalc hN' hrho' R L)
      (hf : f ∈ range w ∪ range (fun z : C × C => w z.1 - w z.2)) :=
    hbound (fun g => UniformGrowthFrechetSpace.toFun F G rho' hsmooth hcalc hN' hrho' R L f g)
      (hcr f hf)
      (fun X => ‖weightedDerivativeCLM F G rho' hsmooth hcalc hN' hrho' R L (a X) f‖)
      (fun X _ => norm_nonneg _) (fun X _ y => ha X f y) Tp rfl
  have hΛ (y : C) : ΛE Tp y = fun q => normOneTruncation hG hi D hK₀ hρ Tp
      (fun g => UniformGrowthFrechetSpace.toFun F G rho' hsmooth hcalc hN' hrho' R L (w y) g)
      q.out := by
    funext q
    simp only [ΛE]
    rw [hw y]
  have hcontv (f : UniformGrowthFrechetSpace F G rho' hsmooth hcalc hN' hrho' R L) :
      Continuous (UniformGrowthFrechetSpace.toFun F G rho' hsmooth hcalc hN' hrho' R L f) :=
    (f : uniformGrowthLevelSubmodule F G rho' hsmooth hcalc R L).val.val.property
  have hinv (f : UniformGrowthFrechetSpace F G rho' hsmooth hcalc hN' hrho' R L) :
      IsLeftInvariantUnder F G (rationalSubgroup F G)
        (UniformGrowthFrechetSpace.toFun F G rho' hsmooth hcalc hN' hrho' R L f) := by
    rintro k ⟨r, rfl⟩ g
    exact evaluate_rational_mul F G _ r g
  have hsubv (f f' : UniformGrowthFrechetSpace F G rho' hsmooth hcalc hN' hrho' R L)
      (g : AdelicGroupPoints F G) :
      UniformGrowthFrechetSpace.toFun F G rho' hsmooth hcalc hN' hrho' R L (f - f') g =
        UniformGrowthFrechetSpace.toFun F G rho' hsmooth hcalc hN' hrho' R L f g -
          UniformGrowthFrechetSpace.toFun F G rho' hsmooth hcalc hN' hrho' R L f' g := by
    simp only [← UniformGrowthFrechetSpace.evalCLM_apply, map_sub]
  have hdiff (y y' : C) : (fun q => ΛE Tp y q - ΛE Tp y' q) = fun q => normOneTruncation hG hi D hK₀ hρ Tp
      (fun g => UniformGrowthFrechetSpace.toFun F G rho' hsmooth hcalc hN' hrho' R L (w y - w y') g)
      q.out := by
    funext q
    rw [hΛ, hΛ]
    simp only [hsubv]
    exact (normOneTruncation_sub hG hi hν D hK₀ hρ Tp (hcontv _) (hcontv _) (hinv _) (hinv _)
      q.out).symm
  let x' : C := ⟨x, hx⟩
  refine ⟨?_, ?_⟩
  · change MemLp (ΛE Tp x') 2 μQ
    rw [hΛ]
    exact (key (w x') (Or.inl ⟨x', rfl⟩)).1
  · rw [← map_nhds_subtype_val x', tendsto_map'_iff]
    have hg : Continuous fun y : C => ENNReal.ofReal (Acst * ∑ X ∈ ops,
        ‖weightedDerivativeCLM F G rho' hsmooth hcalc hN' hrho' R L (a X) (w y - w x')‖) := by
      refine ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_finsetSum _ fun X _ => ?_))
      simp only [map_sub]
      exact (((weightedDerivativeCLM F G rho' hsmooth hcalc hN' hrho' R L (a X)).continuous.comp
        hcw).sub continuous_const).norm
    have h0 : ENNReal.ofReal (Acst * ∑ X ∈ ops,
        ‖weightedDerivativeCLM F G rho' hsmooth hcalc hN' hrho' R L (a X) (w x' - w x')‖) = 0 := by
      simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0 ▸ hg.tendsto x')
      (fun _ => zero_le) (fun y => ?_)
    change eLpNorm (fun q => ΛE Tp y q - ΛE Tp x' q) 2 μQ ≤ _
    rw [hdiff y x']
    exact (key (w y - w x') (Or.inr ⟨(y, x'), rfl⟩)).2

/-- **Continuity in `L²` of truncated holomorphic Eisenstein families (Arthur 1980,
Lemma 1.4).** The truncations `Λ^T E(i e(x))` of a holomorphic family of Eisenstein series depend
continuously in `L²(G(F) \ G(𝔸)¹)` on the coordinates `x ∈ C`, for every sufficiently regular
`T`. -/
theorem localTruncatedEisensteinFamilyL2Continuity :
    LocalTruncatedEisensteinFamilyL2ContinuityStatement :=
  localTruncatedEisensteinFamilyL2Continuity_of_continuation
    (eisensteinMeromorphicContinuation_of_analyticSystem
      Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic
      (eisensteinAnalyticSystem_of_localFiniteness_of_domination uniformGrowthLocalFiniteness
        eisensteinSystemDomination.{0}))

end Langlands.Global
