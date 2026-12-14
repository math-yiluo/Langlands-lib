import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanTranslationData
import Langlands.Representation.RealReductive.RegularTraceUniqueness
import Langlands.Representation.RealReductive.RegularCartanOrbitProjection

/-! # Weyl orbit numerators for a fixed discrete-series character -/
set_option autoImplicit false

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.Algebra LieModule Filter
open scoped _root_.Topology

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

set_option backward.isDefEq.respectTransparency false
private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "Zmap" => LieEnvelopingEquiv.center R.expChartEnvelopingEquiv

/-- The numerators for a regular parameter are indexed by the direct Weyl
action on every Cartan on which the parameter represents the central character. -/
def HasRegularOrbitNumerators (θ : G → ℂ) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (ht : R.IsCartanSubalgebra 𝔱)
    (X : R.cartanSliceSubalgebra 𝔱), IsRealRegular (R.cartanSliceSubalgebra 𝔱) X →
    ∀ (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X)
      (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
      (ν : R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ), R.cartanSliceParameterCharacter ht ν = ξ →
      ∀ [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra 𝔱))],
      Function.Injective (fun w : rootReflectionGroup (R.cartanSliceSubalgebra 𝔱) => w.val ν) →
      ∀ g : G, R.IsRegular g → (∀ Y ∈ 𝔱, R.adjoint g Y = Y) →
        ∃ c, R.HasCartanSliceNumerator B (C.rho X) g θ
          (fun w : rootReflectionGroup (R.cartanSliceSubalgebra 𝔱) => w.val ν) c




set_option maxHeartbeats 850000 in
private theorem verma_germs (ht : R.IsCartanSubalgebra 𝔱) {X : H}
    (hX : IsRealRegular H X) (C : WeightBasis H) (ν : H →ₗ[ℂ] ℂ)
    {θ : G → ℂ} (hgerm : HasRegularEigenfunctionGerms θ
      (R.expChartCentralCharacter (R.cartanSliceParameterCharacter ht ν))) :
    HasRegularEigenfunctionGerms θ
      (highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 ht)
        hX (ν - C.rho X)) := by
  intro y hy
  obtain ⟨f, hf, hi, hz⟩ := hgerm y hy
  refine ⟨f, hf, hi, fun z => (hz z).trans (congrArg (· * f.val y) ?_)⟩
  refine Eq.trans ?_ (highestWeightParameterCharacter_eq_verma _ hX C ν z)
  exact congrArg (highestWeightParameterCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 ht) ν)
    ((Zmap).apply_symm_apply z)

set_option maxHeartbeats 850000 in
private theorem expansion_at_regular [T2Space G] (hR : R.IsInnerType)
    (ht : R.IsCartanSubalgebra 𝔱) {X : H} (hX : IsRealRegular H X)
    (B : SortedWeightBasis H X) (C : WeightBasis H) (ν : H →ₗ[ℂ] ℂ)
    {θ : G → ℂ} (hgerm : HasRegularEigenfunctionGerms θ
      (R.expChartCentralCharacter (R.cartanSliceParameterCharacter ht ν)))
    (hinj : Function.Injective fun w : W => w.val ν) {g : G} (hg : R.IsRegular g)
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) :
    ∃ V ∈ 𝓝 (0 : 𝔱), R.HasCartanSliceExpansion 𝔱 B (C.rho X) ν g V θ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (R.eventually_isRegular_mul_cartanSlice 𝔱 hg)
  refine ⟨Metric.ball 0 r, Metric.ball_mem_nhds _ hr, ?_⟩
  exact R.hasCartanSliceExpansion_of_regularEigenfunctionGerms 𝔱 B hR ht hX C g
    (fun Y => hfix _ Y.property) Metric.isOpen_ball (convex_ball (0 : 𝔱) r).isPreconnected
    (fun _ hx => hball hx) θ ν hinj (R.verma_germs ht hX C ν hgerm)

private theorem symm_inv_action {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W' : Subgroup (E ≃ₗ[ℂ] E)) (ν : E) (w : W') : w.val ν = (w⁻¹).val.symm ν := rfl

set_option maxHeartbeats 600000 in
private theorem reindex_exponential [Fintype W] {X : H} (B : SortedWeightBasis H X)
    {ρ ν : H →ₗ[ℂ] ℂ} {g : G} {θ : G → ℂ} (c : W → ℂ)
    (hc : R.HasCartanSliceNumerator B ρ g θ (fun w : W => w.val.symm ν) c) :
    ∃ b, R.HasCartanSliceNumerator B ρ g θ (fun w : W => w.val ν) b := by
  have heq : (fun w : W => w.val ν) = (fun w : W => (w⁻¹).val.symm ν) :=
    funext (symm_inv_action W ν)
  rw [heq]
  refine ⟨fun w => c w⁻¹, ?_⟩
  refine hc.mono fun x hx => hx.trans ?_
  exact (Equiv.sum_comp (Equiv.inv W) (fun w => c w * Complex.exp
    (R.cartanSliceRestrictForm 𝔱 (w.val.symm ν) x))).symm

set_option maxHeartbeats 600000 in
private theorem numerator_of_expansion_direct [Fintype W] {X : H} (B : SortedWeightBasis H X)
    {ρ ν : H →ₗ[ℂ] ℂ} {g : G} {θ : G → ℂ} (ht : R.IsCartanSubalgebra 𝔱)
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    (he : ∃ V ∈ 𝓝 (0 : 𝔱), R.HasCartanSliceExpansion 𝔱 B ρ ν g V θ) :
    ∃ b, R.HasCartanSliceNumerator B ρ g θ (fun w : W => w.val ν) b := by
  obtain ⟨V, hV, he⟩ := he
  obtain ⟨c, hc⟩ := R.exists_cartanSliceNumerator_of_expansion B ht hfix hV he
  exact R.reindex_exponential B c hc

set_option maxHeartbeats 850000 in
theorem hasRegularOrbitNumerators_of_germs [T2Space G] (hR : R.IsInnerType)
    {θ : G → ℂ} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hgerm : HasRegularEigenfunctionGerms θ (R.expChartCentralCharacter ξ)) :
    R.HasRegularOrbitNumerators θ ξ := by
  intro t ht X hX B C ν hν _ hinj g hg hfix
  rw [← hν] at hgerm
  exact R.numerator_of_expansion_direct B ht hfix
    (R.expansion_at_regular hR ht hX B C ν hgerm hinj hg hfix)

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
  {π : HilbertRepresentation.{v, w} G} {Θ : R.zeroGroup → ℂ}

set_option maxHeartbeats 2000000 in
/-- The given compact formula fixes the central eigenvalues at every regular
point. Neither the representatives nor the Haar measure have to be changed. -/
theorem hasRegularOrbitNumerators_of_discreteSeriesFormula
    (h₀ : R.zeroGroup = ⊤) (ht : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hreg : R.IsRegularParameter 𝔱 lam) (hpos : R.positiveRootsOfForm 𝔱 lam = Δ)
    (hirr : π.IsIrreducible) (hunit : π.IsUnitary) (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (hformula : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ) :
    R.HasRegularOrbitNumerators (Θ ∘ (R.fullSliceEquiv h₀).symm)
      (R.compactCartanCentralCharacter ht hΔ lam) := by
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  have hR := R.isInnerType_of_connectedSpace
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hunit
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hscalar := ((irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hadm).2 _ _ hHC).1 hR
  obtain ⟨ψ, hψ⟩ := exists_hasSpecifiedInfinitesimalCharacter R _ hscalar
  have he : ψ = R.compactCartanCentralCharacter ht hΔ lam := by
    obtain ⟨g, hg, hb, hne⟩ := compactCartanCharacterNonvanishing R (compactCartanExponential R)
      𝔱 ht lam hreg Θ hformula
    obtain ⟨t⟩ := exists_fullSliceCharacterTest h₀ hs hR hirr hunit hΘ hb
    have hf := t.isConjugationInvariantNear (hs := hs) hΘ
    ext z
    apply mul_right_cancel₀ hne
    have h := t.rightEvaluation_of_centralAction h₀ hs hR hirr hunit hΘ ψ hψ z
    rw [show (R.fullSliceEquiv h₀).symm (g : G) = g from
      (R.fullSliceEquiv h₀).symm_apply_apply g] at h
    exact h.symm.trans (t.rightEvaluation_of_discreteSeriesFormula ht hΔ hpos hformula hg hb hf z)
  rw [← he]
  apply R.hasRegularOrbitNumerators_of_germs hR
  intro g hg
  obtain ⟨q⟩ := exists_fullSliceCharacterTest h₀ hs hR hirr hunit hΘ
    (R.isRegular_of_isHarishChandraRegular hg)
  refine ⟨q.test, q.eqOn.eventuallyEq_of_mem (q.neighborhood.isOpen.mem_nhds q.mem_neighborhood),
    q.isConjugationInvariantNear (hs := hs) hΘ, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := (Zmap).surjective z
  have hz := q.rightEvaluation_of_centralAction h₀ hs hR hirr hunit hΘ ψ hψ z
  have hchange : R.expChartCentralCharacter ψ ((Zmap) z) = ψ z :=
    congrArg (fun w : R.envelopingCenter => ψ w) ((Zmap).symm_apply_apply z)
  rw [LieEnvelopingEquiv.center_apply, hz, hchange]
  exact congrArg (ψ z * ·) (q.eqOn q.mem_neighborhood).symm

end Langlands.RealReductive.RealReductiveGroup
