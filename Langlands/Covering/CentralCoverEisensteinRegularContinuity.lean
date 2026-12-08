import Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence
import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Global.EisensteinConstantTerm.Height

/-! # Continuity of covering Eisenstein series in the regular region -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

/-- In the regular region, the covering Eisenstein series is continuous in the
covering argument, and its terms are absolutely summable there. -/
def CoverEisensteinRegularContinuityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (φ : E → ℂ),
    Continuous φ → IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      Continuous (eisensteinSeries hK π σ φ lam) ∧
      ∀ e : E, Summable fun c : ParabolicRationalCosets F p =>
        ‖parameterTwist hK π φ lam (σ c.out * e)‖

theorem coverEisensteinRegularContinuity : CoverEisensteinRegularContinuityStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU
    E _ _ _ π σ jU hπ hσ hjU K hK N rho φ hφc hφ hGrowth
  let : LocallyCompactSpace E := hπ.locallyCompactSpace
  obtain ⟨R, hR⟩ := coverEisensteinAbsoluteConvergence F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hφ hGrowth
  obtain ⟨n, ⟨a⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  refine ⟨R, fun lam hlam => ?_⟩
  have hbound (C : Set E) (hC : IsCompact C) :
      ∃ b : ParabolicRationalCosets F p → ℝ, Summable b ∧ ∀ c e, e ∈ C →
        ‖parameterTwist hK π φ lam (σ c.out * e)‖ ≤ b c := by
    obtain ⟨b, hb, hmajorant⟩ := hR C hC n a {a.symm lam} isCompact_singleton (by
      rintro s rfl
      simpa only [LinearEquiv.apply_symm_apply] using hlam)
    exact ⟨b, hb, fun c e he => by
      simpa only [LinearEquiv.apply_symm_apply] using hmajorant c e he (a.symm lam) rfl⟩
  constructor
  · refine continuous_iff_continuousAt.mpr fun e => ?_
    obtain ⟨C, hC, hCe⟩ := exists_compact_mem_nhds e
    obtain ⟨b, hb, hbnd⟩ := hbound C hC
    have hTwist : Continuous (parameterTwist hK π φ lam) :=
      hφc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
    have hon : ContinuousOn (eisensteinSeries hK π σ φ lam) C :=
      continuousOn_tsum (fun _ => (hTwist.comp (continuous_const.mul continuous_id)).continuousOn)
        hb hbnd
    exact hon.continuousAt hCe
  · intro e
    obtain ⟨b, hb, hbnd⟩ := hbound {e} isCompact_singleton
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => hbnd c e rfl) hb

section Average

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]
  (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jH : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}

/-- A continuous rationally invariant function has an integrable covering
constant-term integrand over the compact rational quotient. -/
theorem integrable_coverSubgroupConstantTermIntegrand
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j))]
    (hjH : IsUnipotentLift π σ _ jH) {φ : E → ℂ}
    (hφ : IsLeftInvariantUnder σ.range φ) (hφc : Continuous φ) (e : E) :
    letI : IsClosed (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
    Integrable (fun x : AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j) =>
      φ (jH x.out * e))
      (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range j)) := by
  let : IsClosed (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let measure := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range j)
  let : IsProbabilityMeasure measure :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
  let : BorelSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.rationalQuotientBorelSpace F G _
  let f := coverConstantTermIntegrand j hjH hφ e
  have hf : Continuous f := continuous_coverConstantTermIntegrand j hjH hφ hφc e
  have hi : Integrable f measure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hi.congr (Eventually.of_forall fun x => (congrArg f (Quotient.out_eq x)).symm)

end Average

end Langlands.Covering.CentralCover
