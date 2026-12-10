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

/-- **Harish-Chandra's regularity theorem gives the regular character of a discrete series.**
The theorem is applied to `⁰G`, a Lie group of Harish-Chandra's class for the exponential
charts of `R.zeroReductive hR` (`RealReductiveGroup.isHarishChandraClass`), to its maximal
compact subgroup, and to the restriction of the representation to `⁰G`, which is unitary,
irreducible and admissible. Restrictions of tests in `TestFunction R χ` are tests on `⁰G`,
regular elements of `G` in `⁰G` are regular in the sense of Harish-Chandra, and central
elements of `G` in `⁰G` are central in `⁰G`. -/
theorem discreteSeriesRegularCharacterReduction :
    DiscreteSeriesRegularCharacterReductionStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ _ hHC hR μ hμ π χ ωz hirr hds hχ hω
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
  have hχ' : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x := by
    intro a x
    rw [hχ, Units.val_inv_eq_inv_val]
  have : Nontrivial π.Space := hirr.1
  obtain ⟨⟨hSinner, -, -, -⟩, -, hb, hc1, -, -⟩ := compactCentreTraceTransfer.{u, v, w} 𝔸 G R hR χ
    (continuous_splitCharacter_of_action π χ hχ')
  have hirr0 : (π.restrict R.zeroGroup).IsIrreducible := ((hb π hχ').1).mp hirr
  have hunit0 : (π.restrict R.zeroGroup).IsUnitary := fun g x y => hds.1 g x y
  let π' : IrreducibleUnitaryHilbertRepresentation.{v, w} R.zeroGroup S.maximalCompact :=
    { Space := π.Space
      action := (π.restrict R.zeroGroup).action
      continuous_action := (π.restrict R.zeroGroup).continuous_action
      unitary := hunit0
      irreducible := hirr0
      admissible := S.isAdmissible_of_isIrreducible_isUnitary _ hirr0 hunit0 }
  have htest (f : G → ℂ) (hf : f ∈ TestFunction R χ) :
      (fun g : R.zeroGroup => f g) ∈ manifoldTestFunctions 𝓘(ℝ, S.lieAlgebra) R.zeroGroup := by
    obtain ⟨hs, -, -⟩ := hc1 ⟨f, hf⟩
    exact ⟨hs, hf.2.1⟩
  have := hμ
  obtain ⟨Θ, hΘc, hΘz, hΘt⟩ := hHC S.lieAlgebra S.lieAlgebra 𝓘(ℝ, S.lieAlgebra) R.zeroGroup
    (S.isHarishChandraClass hSinner) S.maximalCompact S.isCompact_maximalCompact
    S.isMaximalCompact.2 μ π'
  refine ⟨Θ, ⟨?_, fun f hf => (hΘt ⟨_, htest f hf⟩).1, fun f hf => ?_⟩, fun z hz g => ?_⟩
  · exact hΘc.mono fun g hg =>
      S.isHarishChandraRegular_of_isRegular hSinner ((R.isRegular_zeroReductive_iff hR g).mpr hg)
  · obtain ⟨-, htc, htr⟩ := hΘt ⟨_, htest f hf⟩
    refine ⟨π'.integratedAction 𝓘(ℝ, S.lieAlgebra) μ ⟨_, htest f hf⟩, htc, htr,
      fun x => ⟨?_, rfl⟩⟩
    have hv : Continuous (fun g : R.zeroGroup => π.action (g : G) x) :=
      π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    exact ((htest f hf).1.continuous.smul hv).integrable_of_hasCompactSupport
      (htest f hf).2.smul_right
  · exact hΘz ⟨⟨z, hz⟩, Subgroup.mem_center_iff.mpr fun h =>
      Subtype.ext (Subgroup.mem_center_iff.mp z.2 h)⟩ (ωz z) (fun v => hω z v) g

end Langlands.RealReductive
