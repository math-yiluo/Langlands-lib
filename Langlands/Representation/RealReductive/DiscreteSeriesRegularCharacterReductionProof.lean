import Langlands.Representation.RealReductive.CompactCentreTraceTransferProof
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionStatement
import Langlands.Representation.RealReductive.MaximalCompactProof
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

/-!
# The regular character of a discrete series from Harish-Chandra's regularity theorem

This module proves `DiscreteSeriesRegularCharacterReductionStatement`: for a linear real
reductive group `G` of inner type, Harish-Chandra's regularity theorem, applied to the group
`⁰G` with the exponential charts of `R.zeroReductive hR`, gives every discrete series of `G`
modulo `A_G` a regular character function on `⁰G`.
-/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis
open scoped ContDiff Manifold InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- If the split component acts on a nonzero Hilbert representation by the scalars
`(χ a)⁻¹`, then `a ↦ χ a` is continuous. -/
theorem continuous_splitCharacter_of_action (π : HilbertRepresentation.{v, w} G)
    [Nontrivial π.Space] (χ : R.splitComponent →* ℂˣ)
    (hχ : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x) :
    Continuous (fun a : R.splitComponent => (χ a : ℂ)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  have hcont : Continuous (fun a : R.splitComponent => ⟪x, π.action (a : G) x⟫_ℂ) :=
    continuous_const.inner
      (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
  have hinv : Continuous (fun a : R.splitComponent => (χ a : ℂ)⁻¹) := by
    refine (hcont.div_const ⟪x, x⟫_ℂ).congr fun a => ?_
    simp only [hχ, inner_smul_right]
    rw [mul_div_assoc, div_self hxx, mul_one]
  exact (hinv.inv₀ fun a => inv_ne_zero (χ a).ne_zero).congr fun a => inv_inv _

/-- Harish-Chandra regularity on `⁰G` gives a regular character on that group
when the restricted representation is irreducible and unitary. -/
theorem exists_regularCharacter_of_isIrreducible_isUnitary_restrict
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (hR : R.IsInnerType) (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (hirr : (π.restrict R.zeroGroup).IsIrreducible)
    (hunit : (π.restrict R.zeroGroup).IsUnitary) :
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction π χ μ Θ ∧
      ∀ (z : Subgroup.center R.zeroGroup) (c : ℂ),
        (∀ x : π.Space, π.action ((z : R.zeroGroup) : G) x = c • x) →
        ∀ g : R.zeroGroup, Θ ((z : R.zeroGroup) * g) = c * Θ g := by
  let S := R.zeroReductive hR
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let : ChartedSpace S.lieAlgebra R.zeroGroup := S.expChartedSpace
  have : LieGroup 𝓘(ℝ, S.lieAlgebra) ∞ R.zeroGroup := S.lieGroup ∞
  have : T2Space R.zeroGroup := S.isEmbedding_complexMatrixRealization.t2Space
  have : SecondCountableTopology
      (Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin _ → Fin _ → ℂ))
  have : SecondCountableTopology R.zeroGroup :=
    S.isEmbedding_complexMatrixRealization.secondCountableTopology
  have hSinner := R.zeroReductive_isInnerType hR
  let π' : IrreducibleUnitaryHilbertRepresentation.{v, w} R.zeroGroup S.maximalCompact :=
    { Space := π.Space
      action := (π.restrict R.zeroGroup).action
      continuous_action := (π.restrict R.zeroGroup).continuous_action
      unitary := hunit
      irreducible := hirr
      admissible := S.isAdmissible_of_isIrreducible_isUnitary _ hirr hunit }
  have htest (f : G → ℂ) (hf : f ∈ TestFunction R χ) :
      (fun g : R.zeroGroup => f g) ∈ manifoldTestFunctions 𝓘(ℝ, S.lieAlgebra) R.zeroGroup := by
    obtain ⟨hs, -, -⟩ := R.restrict_mem_testFunction hR χ hf
    exact ⟨hs, hf.2.1⟩
  have := hμ
  obtain ⟨Θ, hΘc, hΘz, hΘt⟩ := hHC S.lieAlgebra S.lieAlgebra 𝓘(ℝ, S.lieAlgebra) R.zeroGroup
    (S.isHarishChandraClass hSinner) S.maximalCompact S.isCompact_maximalCompact
    S.isMaximalCompact.2 μ π'
  refine ⟨Θ, ⟨?_, fun f hf => (hΘt ⟨_, htest f hf⟩).1, fun f hf => ?_⟩, hΘz⟩
  · exact hΘc.mono fun g hg =>
      S.isHarishChandraRegular_of_isRegular hSinner ((R.isRegular_zeroReductive_iff hR g).mpr hg)
  · obtain ⟨-, htc, htr⟩ := hΘt ⟨_, htest f hf⟩
    refine ⟨π'.integratedAction 𝓘(ℝ, S.lieAlgebra) μ ⟨_, htest f hf⟩, htc, htr,
      fun x => ⟨?_, rfl⟩⟩
    have hv : Continuous (fun g : R.zeroGroup => π.action (g : G) x) :=
      π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    exact ((htest f hf).1.continuous.smul hv).integrable_of_hasCompactSupport
      (htest f hf).2.smul_right

/-- Harish-Chandra regularity gives the regular character of a discrete series.
Its restriction to `⁰G` is unitary and irreducible. Elements of the centre
of `G` that belong to `⁰G` are central in `⁰G`. -/
theorem discreteSeriesRegularCharacterReduction :
    DiscreteSeriesRegularCharacterReductionStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ _ hHC hR μ hμ π χ ωz hirr hds hχ hω
  have hχ' (a : R.splitComponent) (x : π.Space) :
      π.action (a : G) x = (χ a : ℂ)⁻¹ • x := by
    rw [hχ, Units.val_inv_eq_inv_val]
  obtain ⟨Θ, hΘ, hΘz⟩ := exists_regularCharacter_of_isIrreducible_isUnitary_restrict
    hHC hR μ hμ π χ ((R.isIrreducible_iff_restrict hR χ π hχ').mp hirr) hds.1
  refine ⟨Θ, hΘ, fun z hz g => ?_⟩
  exact hΘz ⟨⟨z, hz⟩, Subgroup.mem_center_iff.mpr fun h =>
    Subtype.ext (Subgroup.mem_center_iff.mp z.2 h)⟩ (ωz z) (fun x => hω z x) g

end Langlands.RealReductive
