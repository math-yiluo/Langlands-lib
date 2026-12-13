import Langlands.Representation.RealReductive.CartanLeviQuotientMeasure

/-! # Integration over the quotient by a θ-stable Cartan subgroup in Levi, nilradical and
compact coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup _root_.Topology
open Langlands.LinearLieGroup
open scoped NNReal ENNReal

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include h𝔥 hSplit

/-- **Integration over `H\⁰G` in Levi, nilradical and compact coordinates.** For a θ-stable
Cartan subgroup `H = T A₀` whose split part is the split component of `P` and compatible
measures `ν` on `H\⁰G` and `νL` on `T\⁰L`, there is a constant `C ∈ (0, ∞)` such that every
measurable `g : H\⁰G → [0, ∞]` has
`∫ g dν = C ∫_{T\⁰L} ∫_N ∫_K g(H m n k) dk dn dm`, and every continuous `ν`-integrable
`g : H\⁰G → ℂ` has `q ↦ ∫_N ∫_K g(q n k) dk dn` integrable on `T\⁰L` and the same identity of
Bochner integrals, with `C` replaced by its real value. -/
theorem exists_lintegral_integral_cartanLeviQuotient
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hν : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (μL : Measure P.leviGroup.zeroGroup) [μL.IsHaarMeasure]
    (μT : Measure (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))) [μT.IsHaarMeasure]
    [IsMulRightInvariant μT]
    (νL : Measure (LeftQuotient (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))))
    (hνL : IsCompatible (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) μL μT νL)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      (∀ g : LeftQuotient (R.cartanSubgroup 𝔥) → ℝ≥0∞, Measurable g →
        ∫⁻ q, g q ∂ν = C * ∫⁻ q, ∫⁻ n, ∫⁻ k,
          g (P.cartanLeviQuotientMap h𝔥 hSplit (q, (n, k))) ∂R.maximalCompactHaar ∂μN ∂νL) ∧
      (∀ g : LeftQuotient (R.cartanSubgroup 𝔥) → ℂ, Continuous g → Integrable g ν →
        Integrable (fun q => ∫ n, ∫ k,
          g (P.cartanLeviQuotientMap h𝔥 hSplit (q, (n, k))) ∂R.maximalCompactHaar ∂μN) νL ∧
        ∫ q, g q ∂ν = C.toReal • ∫ q, ∫ n, ∫ k,
          g (P.cartanLeviQuotientMap h𝔥 hSplit (q, (n, k))) ∂R.maximalCompactHaar ∂μN ∂νL) := by
  let L := P.leviGroup
  let T := L.cartanSubgroup (P.leviCartan 𝔥)
  let κ := R.maximalCompactHaar
  obtain ⟨C, hC0, hCt, hν'⟩ :=
    P.exists_eq_smul_map_cartanLeviQuotientMap h𝔥 hSplit μ μH ν hν μL μT νL hνL μN
  have : T2Space G := R.t2Space
  have := R.secondCountableTopology
  have : T2Space P.leviSubgroup := L.t2Space
  have := L.locallyCompactSpace_zeroGroup
  have := L.secondCountableTopology_zeroGroup
  have : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology R.maximalCompact :=
    TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)
  have hT : IsClosed (T : Set L.zeroGroup) := L.isClosed_cartanSubgroup _
  have : LocallyCompactSpace (LeftQuotient T) := leftQuotient_locallyCompactSpace T
  have : SecondCountableTopology (LeftQuotient T) :=
    (leftQuotient_isOpenQuotientMap T).secondCountableTopology
  have : νL.Regular := hνL.regular
  have : SFinite νL := inferInstance
  have : SFinite μN := inferInstance
  have : SFinite (μN.prod κ) := inferInstance
  have hΨc := P.continuous_cartanLeviQuotientMap h𝔥 hSplit
  have hΨ : Measurable (P.cartanLeviQuotientMap h𝔥 hSplit) := hΨc.measurable
  refine ⟨C, hC0, hCt, ?_, ?_⟩
  · intro g hg
    rw [hν', lintegral_smul_measure, lintegral_map hg hΨ, smul_eq_mul,
      lintegral_prod (fun z => g (P.cartanLeviQuotientMap h𝔥 hSplit z))
        (hg.comp hΨ).aemeasurable]
    congr 1
    refine lintegral_congr fun q => ?_
    exact lintegral_prod _ ((hg.comp hΨ).comp measurable_prodMk_left).aemeasurable
  · intro g hg hint
    have hgΨ : Continuous (g ∘ P.cartanLeviQuotientMap h𝔥 hSplit) := hg.comp hΨc
    have hint' : Integrable (g ∘ P.cartanLeviQuotientMap h𝔥 hSplit) (νL.prod (μN.prod κ)) := by
      rw [hν', integrable_smul_measure hC0 hCt] at hint
      exact (integrable_map_measure hg.aestronglyMeasurable hΨ.aemeasurable).mp hint
    have hinner : (fun q => ∫ p, g (P.cartanLeviQuotientMap h𝔥 hSplit (q, p)) ∂(μN.prod κ))
        =ᵐ[νL] fun q => ∫ n, ∫ k, g (P.cartanLeviQuotientMap h𝔥 hSplit (q, (n, k))) ∂κ ∂μN := by
      filter_upwards [hint'.prod_right_ae] with q hq
      exact integral_prod _ hq
    refine ⟨hint'.integral_prod_left.congr hinner, ?_⟩
    rw [hν', integral_smul_measure, integral_map hΨ.aemeasurable hg.aestronglyMeasurable,
      integral_prod (fun z => g (P.cartanLeviQuotientMap h𝔥 hSplit z)) hint',
      integral_congr_ae hinner]

end Langlands.RealReductive.ParabolicPair
