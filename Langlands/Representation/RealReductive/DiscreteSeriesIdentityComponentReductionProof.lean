import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentReductionStatement
import Langlands.Representation.RealReductive.CompactCartanIdentityComponentProof
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.Archimedean.FiniteIndexSquareIntegrableRestrictionProof
import Langlands.Representation.Archimedean.FiniteIndexSquareIntegrableInductionProof

/-! # The discrete-series existence criterion on the identity component -/

open MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] (R : RealReductiveGroup 𝔸 G) [BorelSpace G]

/-- Restriction and induction compare the coefficient conditions, and the
common Lie algebra identifies the two compact Cartan conditions. -/
theorem discreteSeriesIdentityComponentReduction :
    DiscreteSeriesIdentityComponentReductionStatement.{u, v, w} R := by
  let H := Subgroup.connectedComponentOfOne G
  intro _ _ μ hμ
  let : μ.IsHaarMeasure := hμ
  obtain ⟨hnormal, _, hfinite, hCartan, _⟩ := compactCartanIdentityComponent R
  let : H.Normal := hnormal
  let : Finite (G ⧸ H) := hfinite
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hopen : IsOpen (H : Set G) := R.isOpen_connectedComponentOfOne
  let ν := μ.comap (Subtype.val : H → G)
  have hν : ν.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) (f := H.subtype) μ
      hopen.isOpenEmbedding_subtypeVal
  have hrestrict :
      (∃ π : HilbertRepresentation.{v, w} G, π.IsIrreducible ∧ π.IsUnitary ∧
        ∀ x y, MemLp (fun g => ⟪x, π.action g y⟫_ℂ) 2 μ) ↔
      (∃ σ : HilbertRepresentation.{v, w} H, σ.IsIrreducible ∧ σ.IsUnitary ∧
        ∀ x y, MemLp (fun h => ⟪x, σ.action h y⟫_ℂ) 2 ν) := by
    constructor
    · rintro ⟨π, hirr, hunit, hLp⟩
      have h := finiteIndexSquareIntegrableRestriction (G := G) (E := π.Space)
      obtain ⟨_, M, hclosed, hM, hcont, hirrM, hunitM, hLpM⟩ :=
        h H hopen μ hμ π.action π.continuous_action hunit hirr hLp
      let : CompleteSpace M := hclosed.completeSpace_coe
      let σ : HilbertRepresentation.{v, w} H :=
        { Space := M
          action := invariantSubmoduleRepresentation (π.action.comp H.subtype) M hM
          continuous_action := hcont }
      exact ⟨σ, hirrM, hunitM, hLpM⟩
    · rintro ⟨σ, hirr, hunit, hLp⟩
      have hright := R.isMulRightInvariant_of_isHaarMeasure μ
      have h := finiteIndexSquareIntegrableInduction (G := G) (E := σ.Space)
      obtain ⟨M, hclosed, action, hcont, hirrM, hunitM, hLpM⟩ :=
        h H hopen μ hμ hright σ.action σ.continuous_action hunit hirr hLp
      let : CompleteSpace M := hclosed.completeSpace_coe
      let π : HilbertRepresentation.{v, w} G :=
        { Space := M
          action := action
          continuous_action := hcont }
      exact ⟨π, hirrM, hunitM, hLpM⟩
  exact ⟨hν, ⟨fun h => (hrestrict.symm.trans h).trans hCartan.symm,
    fun h => (hrestrict.trans h).trans hCartan⟩⟩

end Langlands.RealReductive
