import Langlands.Representation.RealReductive.CompactCentreTraceTransferProof
import Langlands.Representation.RealReductive.CompactCentreTemperedProof
import Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

/-! # The compact Cartan character formula from the parametrization of discrete series -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- The passage from `G` to `⁰G` (`CompactCentreTraceTransferStatement`) and the transfer of
the discrete series to `⁰G` (`CompactCentreTemperedStatement`) give
`DiscreteSeriesCompactCartanCharacterReductionStatement`. -/
theorem discreteSeriesCompactCartanCharacterReduction_of_transfer
    (h15 : CompactCentreTraceTransferStatement.{u, v, w})
    (h65 : CompactCentreTemperedStatement.{u, v, w}) :
    DiscreteSeriesCompactCartanCharacterReductionStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ _ hParam hR hconn μ hμ
  dsimp only
  intro _ _ 𝔱 h𝔱 π η hirr hds hη hact
  obtain ⟨⟨-, hsplit, htop, -⟩, -, hb, hc1, -, hc3⟩ :=
    h15 𝔸 G R hR η (Units.continuous_val.comp hη)
  have hact' : ∀ (a : R.splitComponent) (x : π.Space),
      π.action (a : G) x = (η a : ℂ)⁻¹ • x := fun a x => by
    rw [hact, Units.val_inv_eq_inv_val]
  -- `⁰(⁰G) = ⁰G`, so the inclusion is an isomorphism of topological groups
  have hmem : ∀ g : R.zeroGroup, g ∈ (R.zeroReductive hR).zeroGroup := fun g => by
    rw [htop]
    exact Subgroup.mem_top g
  let e : (R.zeroReductive hR).zeroGroup ≃ₜ* R.zeroGroup :=
    { toFun := Subtype.val
      invFun := fun g => ⟨g, hmem g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hval : MeasurableEmbedding
      (Subtype.val : (R.zeroReductive hR).zeroGroup → R.zeroGroup) :=
    e.toHomeomorph.measurableEmbedding
  obtain ⟨μ₀, hμ₀, hmap⟩ : ∃ μ₀ : Measure (R.zeroReductive hR).zeroGroup,
      μ₀.IsHaarMeasure ∧ μ₀.map Subtype.val = μ := by
    refine ⟨μ.map e.symm, ContinuousMulEquiv.isHaarMeasure_map μ e.symm, ?_⟩
    rw [Measure.map_map continuous_subtype_val.measurable
      (show Measurable e.symm from e.symm.continuous.measurable)]
    exact Measure.map_id
  -- the restriction to `⁰G` is an irreducible discrete series of `⁰G`
  have hirr₀ : (π.restrict R.zeroGroup).IsIrreducible := ((hb π hact').1).mp hirr
  have hds₀ : IsDiscreteSeries (R.zeroReductive hR) (π.restrict R.zeroGroup) μ₀ :=
    ((h65 𝔸 G R hR π).2 μ μ₀ hmap).2.mp hds
  obtain ⟨h1, -, -, h4, -⟩ := hParam hR hconn μ₀ hμ₀ 𝔱 h𝔱
  obtain ⟨lam, -, hpar⟩ := h1 (π.restrict R.zeroGroup) hirr₀ hds₀
  obtain ⟨η₀, Θ₀, ⟨hΘc, hΘi, hΘt⟩, hformula⟩ := hpar.2.2.2.2.2.2
  -- the split component of `⁰G` is trivial, so `η₀ = 1`
  have hη₀ : η₀ = 1 := MonoidHom.ext fun a => by
    have hbot : ∀ x ∈ (R.zeroReductive hR).splitComponent, x = 1 := by
      rw [hsplit]
      exact fun x hx => Subgroup.mem_bot.mp hx
    have ha : a = 1 := Subtype.ext (hbot a a.property)
    rw [ha, map_one, map_one]
  subst hη₀
  refine ⟨lam, μ₀, fun g => Θ₀ (e.symm g), hmap, hpar, ⟨?_, ?_, ?_⟩, hformula, h4 lam _ hpar⟩
  · -- continuity on the regular set
    refine hΘc.comp e.symm.continuous.continuousOn fun g hg => ?_
    exact (R.isRegular_zeroReductive_iff hR g).mpr hg
  · -- integrability
    intro φ hφ
    rw [← hmap, hval.integrable_map_iff]
    exact hΘi _ (hc1 ⟨φ, hφ⟩)
  · -- the trace
    intro φ hφ
    have heq : ∫ g : R.zeroGroup, φ (g : G) * Θ₀ (e.symm g) ∂μ =
        ∫ g : (R.zeroReductive hR).zeroGroup, φ ((g : R.zeroGroup) : G) * Θ₀ g ∂μ₀ := by
      rw [← hmap, hval.integral_map]
      rfl
    rw [heq]
    exact (hc3 π hact' μ μ₀ hmap ⟨φ, hφ⟩ _).mpr (hΘt _ (hc1 ⟨φ, hφ⟩))

/-- `DiscreteSeriesCompactCartanCharacterReductionStatement`: for every real reductive group,
the parametrization of the discrete series of a connected `⁰G`
(`DiscreteSeriesParametrizationStatement`) implies the compact Cartan character formula
`DiscreteSeriesCompactCartanCharacterStatement`. The two transfer statements are supplied by
`compactCentreTraceTransfer` and `compactCentreTempered`. -/
theorem discreteSeriesCompactCartanCharacterReduction :
    DiscreteSeriesCompactCartanCharacterReductionStatement.{u, v, w} :=
  discreteSeriesCompactCartanCharacterReduction_of_transfer compactCentreTraceTransfer
    compactCentreTempered

end Langlands.RealReductive
