import Langlands.Representation.RealReductive.RegularizedMeasureFromMultiplierStatement
import Langlands.Representation.RealReductive.CartanTubeNeighborhoodProof
import Langlands.Representation.RealReductive.FiniteLengthTraceExtension
import Langlands.Representation.RealReductive.CasimirMultiplierTrace
import Langlands.Representation.RealReductive.TraceCasimirFormProof
import Langlands.Representation.RealReductive.KFiniteDensityTrace
import Langlands.Representation.RealReductive.Bridge.BasicLineTrace
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement

/-!
# Regularized central measures from Casimir multipliers: proof

Labesse's regularization (1991, Proposition 4) of a central `K`-finite measure `φ dk` by the
Casimir multipliers of `KFiniteMultiplierStatement`. See the Markdown file beside this one.
-/

noncomputable section

open MeasureTheory Langlands.LinearLieGroup
open scoped Manifold ContDiff Topology

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

section Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
theorem coe_subgroup_inclusion_self {H : Subgroup G} (h : H ≤ H) :
    (⇑(Subgroup.inclusion h) : H → H) = id :=
  funext fun _ => Subtype.ext rfl

/-- The image of a Haar measure under the identification of equal subgroups is a Haar
measure. -/
theorem isHaarMeasure_map_inclusion [IsTopologicalGroup G] {H₁ H₂ : Subgroup G} (hH : H₁ = H₂)
    [m₁ : MeasurableSpace H₁] [b₁ : BorelSpace H₁] [m₂ : MeasurableSpace H₂]
    [b₂ : BorelSpace H₂] (μ : Measure H₁) [μ.IsHaarMeasure] :
    (μ.map (Subgroup.inclusion hH.le)).IsHaarMeasure := by
  subst hH
  obtain rfl : m₁ = m₂ := b₁.measurable_eq.trans b₂.measurable_eq.symm
  rw [coe_subgroup_inclusion_self, Measure.map_id]
  infer_instance

/-- Traces on equal subgroups, for corresponding measures. -/
theorem hasTraceOn_of_map_inclusion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : G →* (V →L[ℂ] V)) {H₁ H₂ : Subgroup G} (hH : H₁ = H₂)
    [m₁ : MeasurableSpace H₁] [b₁ : BorelSpace H₁] [m₂ : MeasurableSpace H₂]
    [b₂ : BorelSpace H₂] (μ : Measure H₁) {f : G → ℂ} {c : ℂ}
    (h : HasTraceOn π H₂ (μ.map (Subgroup.inclusion hH.le)) f c) : HasTraceOn π H₁ μ f c := by
  subst hH
  obtain rfl : m₁ = m₂ := b₁.measurable_eq.trans b₂.measurable_eq.symm
  rw [coe_subgroup_inclusion_self, Measure.map_id] at h
  exact h

end Subgroup

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Labesse's regularization of a central measure on `K`** (Labesse 1991, Proposition 4):
the proof of `RegularizedMeasureFromMultiplierStatement`. -/
theorem regularizedMeasureFromMultiplier (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    RegularizedMeasureFromMultiplierStatement.{u, v, w} R := by
  intro hKFM _hTA _hconn hcs hzero N Y s hY hs φ hφc _hφinv hφfg c hvan μ hμ W hW
  have hinner : R.IsInnerType := R.isInnerType_of_connectedSpace
  have hφ : R.IsKFiniteDensity φ := ⟨hφc, hφfg⟩
  -- the Casimir form of the trace form and the adapted basis
  obtain ⟨B, hB'⟩ := traceCasimirForm_spec R
  have hdag : ∀ a, R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸) := fun a => by
    rcases hs a with ⟨h1, hp⟩ | ⟨h1, hk⟩
    · rw [h1, one_smul]; exact R.mem_pSpace.1 hp
    · rw [h1, neg_one_smul]; exact R.mem_realKAlgebra.1 hk
  have hss : ∀ a, s a * s a = 1 := fun a => by
    rcases hs a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> norm_num
  have hadapt : B.IsAdaptedBasis Y s := B.isAdaptedBasis_of_lieTraceForm hB' hY hdag hss
  have hΩ : R.casimir Y s ∈ R.envelopingCenter := R.casimir_mem_envelopingCenter hY hdag hss
  -- the Haar measure on `⊤`
  let μ' : Measure (⊤ : Subgroup G) := μ.map (Subgroup.inclusion hzero.le)
  have hμ' : μ'.IsHaarMeasure := isHaarMeasure_map_inclusion hzero μ
  -- Casimir multipliers for the identity automorphism
  obtain ⟨M, _M', hM1, -, -, -, -, -, hM3, hM4⟩ :=
    hKFM RealReductiveGroup.SmoothKAutomorphism.refl (Or.inl rfl) LinearMap.id
      (fun _ => rfl) B (fun _ _ => rfl) Y s hadapt hΩ μ' hμ'
  obtain ⟨α, hα0, hα1, -⟩ := hM4 c
  obtain ⟨ε, hε, hεW⟩ := cartanTubeNeighborhood R B W hW
  obtain ⟨j, hj⟩ := (hα0.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)).exists
  have hj' : |(α j).radius| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hj
  let a₀ : R.kFiniteDistributionAlgebra :=
    ⟨R.densityOperator φ, R.densityOperator_mem_kFiniteDistributionAlgebra hφ⟩
  let fb := M (α j) a₀
  have hfb : (fb : G → ℂ) ∈ R.biKFiniteTestFunctions := fb.2
  obtain ⟨hsmooth, hcompact⟩ := (R.mem_smoothTestFunctions).1 hfb.1
  have hfcont : Continuous (fb : G → ℂ) := by
    let _ := moduleNormedRing 𝔸
    let _ := moduleNormedAlgebra 𝔸
    let _ := R.expChartedSpace
    exact hsmooth.continuous
  refine ⟨fb, hsmooth, hcompact, (hM3 (α j) a₀).trans (hεW _ hj'), ?_, ?_⟩
  · obtain ⟨-, W', hW', hW'f⟩ := hfb
    exact hW'.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 hW'f))
  intro V hadm ρ dπ h hfin
  obtain ⟨c₀, hc₀⟩ := exists_hasTraceOn_maximalCompact_of_isKFiniteDensity R V hadm hφ
  refine ⟨c₀, hc₀, hasTraceOn_of_map_inclusion V.action hzero μ ?_⟩
  refine hasTraceOn_top_of_hasFiniteLength R μ' hfb φ ?_ V hadm ρ dπ h hfin c₀ hc₀
  intro V' hadm' ρ' dπ' h' hirr' c' hc'
  obtain ⟨χ, hχ⟩ :=
    exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible R hinner h' hirr' hadm'
  have hM := (hM1 V' hadm' ρ' dπ' h' χ hχ (α j)).1 a₀
  have htr := hasTraceOn_top_of_densityOperator R V' μ' hfcont hcompact hφc
    ((α j).transform (χ ⟨R.casimir Y s, hΩ⟩)) hM hc'
  by_cases hχc : χ ⟨R.casimir Y s, hΩ⟩ = c
  · rwa [hα1 j χ hχc, one_mul] at htr
  · have hscalar : ∀ x, UniversalEnvelopingAlgebra.lift ℂ dπ' (R.casimir Y s) x =
        χ ⟨R.casimir Y s, hΩ⟩ • x := fun x => by
      have := LinearMap.congr_fun (hχ ⟨R.casimir Y s, hΩ⟩) x
      simpa using this
    have h0 := hvan V' hadm' ρ' dπ' h' hirr' _ hscalar hχc
    have hc0 : c' = 0 := hc'.unique h0
    rw [hc0, mul_zero] at htr
    rwa [hc0]

end Langlands.RealReductive
