import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesExhaustion
import Langlands.Representation.RealReductive.DiscreteSeriesCartanExpansionReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesFullSliceCartanFormula
import Langlands.Representation.RealReductive.NondegenerateLimitCartanExpansion
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.InducedCharacterFullLeviTrace
import Langlands.Representation.RealReductive.RegularCharacterInnerConjugation
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesParametrizationStatement
import Langlands.Representation.RealReductive.TraceSubquotient

/-! # Alternating Weyl expansions from discrete-series models -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

/-- An equivalent representation has a regular parameter for some compact Cartan
and some Haar measure. Its Hilbert space may be in a different universe. -/
def HasDiscreteSeriesParameterModel (R : RealReductiveGroup A G)
    (π : HilbertRepresentation.{v, w} G) : Prop :=
  ∃ (σ : HilbertRepresentation.{v, w'} G) (_ : σ.IsEquivalent π)
    (𝔟 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔟 →ₗ[ℝ] ℂ)
    (_ : MeasurableSpace R.zeroGroup) (_ : BorelSpace R.zeroGroup) (ν : Measure R.zeroGroup),
      R.IsDiscreteSeriesOfParameter 𝔟 lam ν σ

/-- Recover the parameter on a prescribed compact Cartan at the given measure.
Unitarity and square integrability of the original action are supplied independently. -/
theorem HasDiscreteSeriesParameterModel.exists_parameter {R : RealReductiveGroup A G}
    {π : HilbertRepresentation.{v, w} G} (h : R.HasDiscreteSeriesParameterModel.{u,v,w,w'} π)
    (hI : R.IsInnerType) [m : MeasurableSpace R.zeroGroup] [b : BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} (hμ : μ.IsHaarMeasure) (hirr : π.IsIrreducible)
    (hπ : IsDiscreteSeries R π μ)
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱) :
    ∃ lam : 𝔱 →ₗ[ℝ] ℂ, R.IsDiscreteSeriesOfParameter 𝔱 lam μ π := by
  obtain ⟨σ, ⟨e, he⟩, 𝔟, lam, m', b', ν, hσ⟩ := h
  have hm : m' = m := b'.measurable_eq.trans b.measurable_eq.symm
  subst m'
  have hcanonical : m = borel R.zeroGroup := b.measurable_eq
  subst m
  obtain ⟨k, hk⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan hσ.1 h𝔱
  let a : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  have ha : R.conjSubalgebra (a : G) 𝔟 = 𝔱 := hk
  obtain ⟨_, hHC, hreg, hν, _, _, χ, Θ, hΘ, hformula⟩ :=
    R.isDiscreteSeriesOfParameter_cartanConj hI ha h𝔱 hσ
  let := hν
  let := hμ
  have hΘμ := hΘ.of_isHaarMeasure (μ' := μ) σ
  refine ⟨_, h𝔱, hHC, hreg, hμ, hirr, hπ, χ, Θ, ⟨hΘμ.1, hΘμ.2.1, ?_⟩, hformula⟩
  intro f hf
  exact hasTraceOn_of_continuousLinearEquiv σ.action π.action R.zeroGroup μ f _ e
    (fun g x => (he g x).symm) (hΘμ.2.2 f hf)

/-- At a prescribed compact Cartan and Haar measure, exhaustion can be tested up to
equivalence without fixing the Cartan or normalization of the models. -/
theorem hasDiscreteSeriesParameterExhaustion_iff_models (R : RealReductiveGroup A G)
    (hI : R.IsInnerType) [m : MeasurableSpace R.zeroGroup] [b : BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} (hμ : μ.IsHaarMeasure)
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱) :
    R.HasDiscreteSeriesParameterExhaustion.{u,v,w} 𝔱 μ ↔
      ∀ π : HilbertRepresentation.{v,w} G, π.IsIrreducible → IsDiscreteSeries R π μ →
        R.HasDiscreteSeriesParameterModel.{u,v,w,w} π := by
  constructor
  · intro h π hirr hπ
    obtain ⟨lam, hp⟩ := h π hirr hπ
    exact ⟨π, ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩, 𝔱, lam, m, b, μ, hp⟩
  · exact fun h π hirr hπ => (h π hirr hπ).exists_parameter hI hμ hirr hπ h𝔱

end RealReductiveGroup

/-- The compact Cartan character formula on the identity component of `⁰G` suffices
for both branches of the Weyl expansion. -/
theorem discreteSeriesCartanExpansion_of_sliceFormulas (R : RealReductiveGroup A G)
    (hFormula : ∀ hI : R.IsInnerType,
      DiscreteSeriesCompactCartanCharacterStatement.{u, v, w} (R.zeroReductive hI).identityComponent) :
    DiscreteSeriesCartanExpansionStatement.{u, v, w} R := by
  intro hconn hI 𝔥 hell P hP μ hμ δ χ Θ hδ hΘ
  let : μ.IsHaarMeasure := hμ
  rcases hδ with hd | hlim
  · exact RealReductiveGroup.exists_weylAlternatingExpansion_of_discreteSeries_of_slice
      hconn hI (hFormula hI) hell hP hd hΘ
  · exact RealReductiveGroup.exists_weylAlternatingExpansion_of_isNondegenerateLimitModuloSplit
      hconn hI hell hP hlim hΘ

set_option maxHeartbeats 1000000 in
/-- A compact central product decomposition and parameter models on the semisimple
groups occurring in it suffice for the alternating expansion, including disconnected `⁰G`. -/
theorem discreteSeriesCartanExpansion_of_derived_models (R : RealReductiveGroup A G)
    (hProduct : ∀ hI : R.IsInnerType,
      CompactCentreDerivedProductStatement (R.zeroReductive hI).identityComponent)
    (hModels : ∀ {D : Type v} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      (S : RealReductiveGroup A D), ConnectedSpace D →
      LieAlgebra.HasTrivialRadical ℝ S.lieAlgebra →
      (Subgroup.center D : Set D).Finite → (∃ 𝔱, S.IsCompactCartan 𝔱) →
      ∀ [MeasurableSpace S.zeroGroup] [BorelSpace S.zeroGroup]
        (ν : Measure S.zeroGroup), ν.IsHaarMeasure →
        ∀ π : HilbertRepresentation.{v,w} D, π.IsIrreducible → IsDiscreteSeries S π ν →
          S.HasDiscreteSeriesParameterModel.{u,v,w,w'} π) :
    DiscreteSeriesCartanExpansionStatement.{u, v, w} R := by
  intro hconn hI 𝔥 hell P hP μ hμ δ χ Θ hδ hΘ
  let : μ.IsHaarMeasure := hμ
  rcases hδ with hd | hlim
  · let R₀ := R.zeroReductive hI
    let S := R₀.identityComponent
    let 𝔱 := R₀.identityComponentCartan (R.zeroCartanSubalgebra hI 𝔥)
    let ν := (R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype
    let : ν.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
    have h𝔱 : S.IsCompactCartan 𝔱 := R₀.isCompactCartan_identityComponentCartan
      (R.zeroCartanSubalgebra hI 𝔥) (R.isCompactCartan_zeroCartanSubalgebra hI hell)
    obtain ⟨Q, hQ⟩ := hProduct hI (connectedSpace_connectedComponentOfOne R.zeroGroup)
      (zeroGroupIdentityComponentCompactCentre R hI)
    obtain ⟨C⟩ := hQ 𝔱 h𝔱
    let : MeasurableSpace Q.derivedGroup.zeroGroup := borel _
    let : BorelSpace Q.derivedGroup.zeroGroup := ⟨rfl⟩
    let : MeasurableSpace (centreIdentityComponent (Subgroup.connectedComponentOfOne R.zeroGroup)) :=
      borel _
    let : BorelSpace (centreIdentityComponent (Subgroup.connectedComponentOfOne R.zeroGroup)) :=
      ⟨rfl⟩
    obtain ⟨m, τ, hm, hτ, hprob, hpush⟩ := Q.haar_product ν inferInstance
    let : m.IsHaarMeasure := hm
    let : τ.IsHaarMeasure := hτ
    let : IsProbabilityMeasure τ := hprob
    have hM := hModels Q.derivedGroup Q.derived_connected Q.derived_semisimple
      Q.derived_finite_center ⟨C.cartan, C.cartan_compact⟩ m hm
    let := Q.derived_connected
    have hExh := C.hasDiscreteSeriesParameterExhaustion_of_derived h𝔱 hpush
      (fun π hirr hπ => (hM π hirr hπ).exists_parameter
        Q.derivedGroup.isInnerType_of_connectedSpace hm hirr hπ C.cartan_compact)
    have hFormula := S.hasDiscreteSeriesCompactCartanCharacterFormulas_of_exhaustion
      (R.lieSplitComponent_identityComponent_zeroReductive hI) hExh
    obtain ⟨V, hV, hstab, hirrV, _, _, hdisc⟩ :=
      R.exists_discreteSeries_on_zeroGroupIdentityComponent hI hd
    have hirr : (δ.restrict R.zeroGroup).IsIrreducible :=
      (R.isIrreducible_iff_restrict hI χ δ
        (by simpa only [Units.val_inv_eq_inv_val] using hd.2.2.2)).mp hd.1
    obtain ⟨θ, lam, Δ, hθ, hΔ, hθformula⟩ := hFormula _ hirrV hdisc
    exact RealReductiveGroup.exists_weylAlternatingExpansion_of_compactCartan_constituent
      hI hconn hell hP hd.2.2.1 hΘ hd.2.1.1 hirr V hV
      (Submodule.nontrivial_iff_ne_bot.mp hirrV.1) hstab hθ hΔ hθformula
  · exact RealReductiveGroup.exists_weylAlternatingExpansion_of_isNondegenerateLimitModuloSplit
      hconn hI hell hP hlim hΘ

/-- Only the exhaustion clause of semisimple parametrization enters the model argument. -/
theorem discreteSeriesCartanExpansion_of_semisimpleParametrization (R : RealReductiveGroup A G)
    (hProduct : ∀ hI : R.IsInnerType,
      CompactCentreDerivedProductStatement (R.zeroReductive hI).identityComponent)
    (hParam : ∀ {D : Type v} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      (S : RealReductiveGroup A D), SemisimpleDiscreteSeriesParametrizationStatement.{u,v,w} S) :
    DiscreteSeriesCartanExpansionStatement.{u,v,w} R := by
  apply discreteSeriesCartanExpansion_of_derived_models.{u,v,w,w} R hProduct
  intro D _ _ _ S hc hs hf ht m b ν hν π hirr hπ
  obtain ⟨𝔱, h𝔱⟩ := ht
  obtain ⟨lam, _, hp⟩ := (hParam S hc hs hf ν hν 𝔱 h𝔱).1 π hirr hπ
  exact ⟨π, ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩, 𝔱, lam, m, b, ν, hp⟩

/-- Specialize an expansion to the case of disconnected `⁰G`. -/
theorem DiscreteSeriesCartanExpansionStatement.disconnected {R : RealReductiveGroup A G}
    (h : DiscreteSeriesCartanExpansionStatement.{u,v,w} R) :
    DiscreteSeriesCartanExpansionDisconnectedStatement.{u,v,w} R := by
  intro hconn hI 𝔥 hell P hP μ hμ _
  exact h hconn 𝔥 hell P hP μ hμ

end Langlands.RealReductive
