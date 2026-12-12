import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.EllipticCartanLocalTraceExpansion
import Langlands.Representation.RealReductive.LimitCompactCartanLocalTrace
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesConjugation
import Langlands.Representation.RealReductive.NondegenerateLimitAdmissibility

/-! # The Weyl expansion of a nondegenerate limit -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

set_option maxHeartbeats 1000000 in
/-- The regular character of a nondegenerate limit modulo the split component
has an alternating Weyl expansion on the elliptic Cartan ρ-cover. -/
theorem exists_weylAlternatingExpansion_of_isNondegenerateLimitModuloSplit
    (hconn : R.IsConnectedRealPoints) (hI : R.IsInnerType)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (hell : R.IsEllipticCartan 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {δ : HilbertRepresentation.{v, w} G}
    {χ : R.splitComponent →* ℂˣ} (hlim : R.IsNondegenerateLimitModuloSplit hI χ δ)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction δ χ μ Θ) :
    ∃ (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c := by
  let R₀ := R.zeroReductive hI
  let H := Subgroup.connectedComponentOfOne R.zeroGroup
  let S := R₀.identityComponent
  let 𝔱 := R₀.identityComponentCartan (R.zeroCartanSubalgebra hI 𝔥)
  let ν := (R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype
  let : ν.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have h𝔱 : S.IsCompactCartan 𝔱 := R₀.isCompactCartan_identityComponentCartan
    (R.zeroCartanSubalgebra hI 𝔥) (R.isCompactCartan_zeroCartanSubalgebra hI hell)
  have hlim₀ : R₀.IsNondegenerateLimit (δ.restrict R.zeroGroup) := hlim.2.2
  let : Nontrivial δ.Space := hlim₀.1.1
  have hscalar := R₀.hasScalarCommutantLC_of_isNondegenerateLimit hlim₀
  obtain ⟨n, C, hinternal, hC⟩ := hlim₀.2
  choose hclosed hstable 𝔟 lam Δ hlimC hnondeg using hC
  refine exists_weylAlternatingExpansion_of_compactCartan_localTrace_internalSum hI hconn hell hP
    hlim.1 hΘ hscalar C hclosed hinternal hstable ?_
  intro j
  have hS : S.IsInnerType := Bridge.isInnerType_identityComponent R₀ (R.zeroReductive_isInnerType hI)
  obtain ⟨k, hk⟩ := S.exists_conjSubalgebra_eq_of_isCompactCartan (hlimC j).1 h𝔱
  have hlim𝔱 := S.isLimitOfDiscreteSeries_cartanConj hS k hk h𝔱 (hlimC j)
  obtain ⟨θ, hθ, hθformula⟩ := hlim𝔱.exists_compactCartanLocalTraceDensity
    (R.isTraceClass_integratedOperator_zeroGroupIdentityComponent hI hlim.1 μ hΘ
      (C j) (hclosed j) (hstable j))
  exact ⟨θ, _, _, hθ, hlim𝔱.2.2.1, hθformula⟩

end Langlands.RealReductive.RealReductiveGroup
